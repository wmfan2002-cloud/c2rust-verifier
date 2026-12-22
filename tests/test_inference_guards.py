"""Regression tests for proof limits, field domains and memory effects."""
import tempfile
import unittest
from pathlib import Path
from automatch import cursor_contracts, finite_contracts, vector_cursor, owned_bytes, tagged_state
from automatch.vendor.memory_ir import MemoryEngine,Pointer,Unsupported
from cvc5 import Kind as K


class GuardTests(unittest.TestCase):
    def make_fill(self,offset,sz,mutable=True,live=True):
        e=MemoryEngine([])
        e._current_path=e.true
        region=dict(bytes=128,attrs='',alignment=8,mutable=mutable)
        env={'__regions__':[region],'__memory__':[[e.bv(77,8)]*128],
             '__initialized__':[[e.false]*128],'__live__':[e.true if live else e.false]}
        ok=e._fill_range(Pointer(0,e.bv(offset)),e.bv(sz),e.bv(99,8),env,'ptr align 1')
        return e,env,str(e.s.simplify(ok))

    def test_fill_wide_and_partial(self):
        for start,count in [(0,128),(6,84),(128,0),(127,1)]:
            e,env,ok=self.make_fill(start,count)
            self.assertEqual(ok,'true')
            for i,b in enumerate(env['__memory__'][0]):
                touched=start<=i<start+count
                self.assertEqual(int(e.s.simplify(b).getBitVectorValue(10)),99 if touched else 77)
                self.assertEqual(str(e.s.simplify(env['__initialized__'][0][i])),str(touched).lower())

    def test_fill_protects_bounds_liveness_and_mutability(self):
        for args in [(0,129),(2,2**64-1),(2**64-1,2),(4,5,False),(8,1,True,False)]:
            self.assertEqual(self.make_fill(*args)[2],'false')

    def test_fill_symbolic_conditional_frame(self):
        e,env,_=self.make_fill(0,0)
        begin=e.s.mkConst(e.sort('i64'),'begin')
        length=e.s.mkConst(e.sort('i64'),'length')
        env['__regions__'][0]['sym_size']=e.bv(96)
        ok=e._fill_range(Pointer(0,begin),length,e.bv(1,8),env,'ptr align 1')
        # Independent 65-bit interval arithmetic. Wrap is impossible in this reference.
        extend=lambda term:e.s.mkTerm(e.s.mkOp(K.BITVECTOR_ZERO_EXTEND,1),term)
        end=e.t(K.BITVECTOR_ADD,extend(begin),extend(length))
        valid=e.t(K.BITVECTOR_ULE,end,e.bv(96,65))
        errors=[e.t(K.DISTINCT,ok,valid)]
        for j in (0,1,64,95,96,127):
            hit=e.t(K.AND,e.t(K.BITVECTOR_ULE,begin,e.bv(j)),e.t(K.BITVECTOR_ULT,e.bv(j,65),end))
            seen=e.t(K.EQUAL,env['__memory__'][0][j],e.bv(1,8))
            errors.append(e.t(K.AND,valid,e.t(K.DISTINCT,seen,hit)))
        e.s.assertFormula(e.disjunction(errors))
        self.assertTrue(e.s.checkSat().isUnsat())

    def test_fill_pointer_slot_rejected(self):
        e,env,_=self.make_fill(0,0)
        env['__ptr_slots__']={(0,8):Pointer(0,e.bv(0))}
        with self.assertRaises(Unsupported):
            e._fill_range(Pointer(0,e.bv(8)),e.bv(1),e.bv(0,8),env,'ptr align 1')

    def test_enum_shifts_and_unsupported_expression(self):
        with tempfile.TemporaryDirectory() as tmp:
            src=Path(tmp)/'types.rs'
            src.write_text('enum F { #[default] A=0, B=1 << 2, C=1 << 3, D } enum G { X=f(1), Y }')
            variants=finite_contracts.rust_enums(Path(tmp))
            self.assertEqual([x['value'] for x in variants['F']],[0,4,8,9])
            self.assertNotIn('G',variants)

    def test_independent_inputs_and_positions(self):
        relation={'max_length':3,'other_bound':2,'mode':'update'}
        self.assertEqual({(v['n'],v['k']) for v in owned_bytes.topologies(relation)},
                         {(n,k) for n in range(4) for k in range(3)})
        self.assertEqual({(v['n'],v['i']) for v in vector_cursor.topologies(relation)},
                         {(n,i) for n in range(4) for i in range(n+1)})
        self.assertEqual(len(cursor_contracts.topologies(dict(relation,operation='initialize'))),4)
        self.assertEqual(len(cursor_contracts.topologies(dict(relation,operation='predicate'))),20)

    def test_ctype_guard_rejects_signed_promotion(self):
        m={'max_length':3,'operation':'predicate'}
        with self.assertRaisesRegex(ValueError,'ctype argument'):
            cursor_contracts.adapters({'body':'{return isdigit(*p);}'},{},None,None,m,
                                      cursor_contracts.topologies(m)[0],True)

    def test_domain_partition_has_no_gaps_or_overlap(self):
        from automatch import array_count,enum_context
        for n in (1,32,64):
            for arity in (1,2):
                ranges=array_count.topologies(dict(count=n,arity=arity))
                self.assertEqual(ranges[0]['lo'],0)
                self.assertEqual(ranges[-1]['hi'],2**31-1)
                self.assertTrue(all(x['hi']+1==y['lo'] for x,y in zip(ranges,ranges[1:])))
                self.assertTrue(all((x['hi']-x['lo']) in (0,31) for x in ranges[:-1]))
        c=enum_context.topologies(dict(mode='prefix_predicate',states=[0,1],max_length=4))
        self.assertEqual(len({(v['state'],v['n'],v['k']) for v in c}),30)
        self.assertTrue(all(0<=v['k']<=v['n']<=4 for v in c))

    def test_context_frame_requires_private_non_escaping_scalar(self):
        e=MemoryEngine([],subject=dict(context_frame=dict(symbol='config',value=1)))
        decl='@config = internal unnamed_addr global i32 0, align 4'
        for ir in [decl.replace('internal ','hidden '),decl.replace('i32','i8'),
                   decl+'\n  call void @escape(ptr @config)',decl+'\n  store volatile i32 1, ptr @config, align 4']:
            e.current_ir=ir
            with self.assertRaises(Unsupported):e._bind_context_frame({})
        state=dict(__regions__=[],__live__=[],__initialized__=[],__memory__=[])
        e.current_ir=decl+'\n  %1 = load i32, ptr @config, align 4'
        e._bind_context_frame(state)
        self.assertEqual(str(e.s.simplify(e.return_obligation(state))),'true')
        state['__memory__'][0][0]=e.bv(0,8)
        self.assertEqual(str(e.s.simplify(e.return_obligation(state))),'false')

    def test_sentinel_only_under_closed_non_escaping_use(self):
        ir='@.str = private unnamed_addr constant [2 x i8] c"S\\00", align 1\n@slot = hidden local_unnamed_addr global ptr @.str, align 8\n'
        body='  %1 = call ptr @malloc(i64 5)\n  %2 = load ptr, ptr @slot, align 8\n  %3 = icmp eq ptr %1, %2'
        parse=MemoryEngine._readonly_sentinels
        self.assertEqual(parse(ir+body,body),[('@slot',['@.str'],8)])
        for bad in [ir.replace('hidden ',''),ir+'  store ptr null, ptr @slot, align 8\n',
                    ir+'  call void @escape(ptr @slot)\n',ir+'module asm "x"\n']:
            self.assertFalse(parse(bad+body,body))
        for bad in [body.replace('@malloc','@other'),body+'\n  %4 = load i8, ptr %2, align 1',
                    body.replace('ptr %1, %2','ptr @.str, %2')]:
            self.assertFalse(parse(ir+bad,bad))

    def test_bit_reader_requests_cover_exact_defined_assertion_domain(self):
        from automatch import bit_reader
        for op in ('refill','consume','refill_consume'):
            c,r,maximum=bit_reader.limits(op)
            self.assertEqual(c,r)
            self.assertIn(c,('b','32-((32-b)&7)'))
            for b in range(33):
                bound=b if c=='b' else 32-((32-b)&7)
                actual={min(raw,bound,maximum) for raw in range(256)}
                expected=set()
                for request in range(33):
                    remaining=b
                    if op!='consume':
                        while remaining<request:remaining+=8
                    if request>remaining or remaining>32:continue
                    if op!='refill' and request>=32:continue
                    expected.add(request)
                self.assertEqual(actual,expected,(op,b))
        cases=bit_reader.topologies(dict(max_length=4))
        self.assertEqual({(q['n'],q['i']) for q in cases},
                         {(n,i) for n in range(5) for i in range(n+1)})

    def test_reader_needs_declared_assertions_and_exact_refill_stride(self):
        from automatch.bit_reader import _operation
        body='{ assert(k>=0 && k<=32); while(s->n < k) {s->n+=8;} assert(s->n<=32); }'
        self.assertEqual(_operation(body,'s','k','acc','n'),'refill')
        for wrong in [body.replace('+=8','+=4'),body.replace('assert(s->n<=32);','')]:
            self.assertIsNone(_operation(wrong,'s','k','acc','n'))
