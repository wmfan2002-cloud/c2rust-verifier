import json
from pathlib import Path
import tempfile
import time
import unittest
from automatch.extract import extract_pair
from automatch.verify import verify_pair,_execute
from automatch.prepare import prepare_c
from automatch.repair import repair
from automatch.feedback import verification_cycle


class WorkflowTests(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory();self.addCleanup(self.tmp.cleanup)
        self.root=Path(self.tmp.name).resolve();self.c=self.root/'c';self.r=self.root/'rust'
        self.c.mkdir();(self.r/'src').mkdir(parents=True)
        (self.r/'Cargo.toml').write_text('[package]\nname="repair_fixture"\nversion="0.1.0"\nedition="2021"\n')

    def test_generated_header_and_captured_flags(self):
        (self.c/'main.c').write_text('#include "generated.h"\nint calculate(void){return VALUE;}')
        (self.c/'Makefile').write_text('all: main.o\ngenerated.h:\n\tprintf "#define VALUE 7\\n" > generated.h\nmain.o: main.c generated.h\n\t$(CC) -DREAL_CONFIGURATION=1 -c main.c -o main.o\n')
        result=prepare_c(self.c,self.root/'prepare',_execute,time.monotonic()+30)
        self.assertEqual(result['status'],'prepared',result)
        self.assertIn('generated.h',result['generated_or_modified_files'])
        rows=json.loads((self.root/'prepare/compile_commands.json').read_text())
        self.assertIn('-DREAL_CONFIGURATION=1',rows[0]['arguments'])

    def test_automatic_link_and_cache_invalidation(self):
        (self.c/'main.c').write_text('unsigned int helper(unsigned int);unsigned int calculate(unsigned int x){return helper(x);}')
        (self.c/'helper.c').write_text('unsigned int helper(unsigned int x){return x+3;}')
        (self.r/'src/lib.rs').write_text('fn compute(x:u32)->u32{x.wrapping_add(3)}')
        cs,rs=extract_pair(self.c,self.r);c=next(f.to_dict() for f in cs if f.name=='calculate');r=rs[0].to_dict();c['build_cache']=str(self.root/'cache')
        m=[{'c_arg':'x','rust_arg':'x'}]
        a=verify_pair(c,r,m,self.c,self.r,self.root/'first',60)
        b=verify_pair(c,r,m,self.c,self.r,self.root/'cached',60)
        self.assertEqual(a['status'],'PROVED_SCOPED',a);self.assertTrue(b['build_configuration']['c_link']['provider_cache_hit'])
        (self.c/'helper.c').write_text('unsigned int helper(unsigned int x){return x+4;}')
        d=verify_pair(c,r,m,self.c,self.r,self.root/'changed',60)
        self.assertEqual(d['status'],'DIFFERENT',d);self.assertFalse(d['build_configuration']['c_link']['provider_cache_hit'])

    def test_repair_requires_fixed_proof_oracle_and_regression(self):
        (self.c/'main.c').write_text('unsigned int calculate(unsigned int x){return x+1;}')
        (self.r/'src/lib.rs').write_text('fn compute(x:u32)->u32{x.wrapping_add(2)}\n#[test] fn smoke(){assert!(compute(0)>0);}\n')
        cs,rs=extract_pair(self.c,self.r);c=cs[0].to_dict();r=next(f.to_dict() for f in rs if f.name=='compute')
        result=verify_pair(c,r,[{'c_arg':'x','rust_arg':'x'}],self.c,self.r,self.root/'before',60)
        self.assertEqual(result['status'],'DIFFERENT',result)
        fixed=repair(self.root/'before',self.c,self.r,self.root/'repair',max_patches=2,timeout=60,test_timeout=60)
        self.assertTrue(fixed['accepted'],fixed)
        self.assertEqual(fixed['patches'][-1]['proof_status'],'PROVED_SCOPED')
        self.assertFalse(fixed['translation_defect_confirmed'])
        self.assertTrue(fixed['source_inputs_unchanged'])
        self.assertTrue(fixed['patches'][-1]['proof_source_integrity'])
        self.assertFalse((Path(fixed['repaired_rust_root'])/'Cargo.lock').exists())
        self.assertIn('wrapping_add(2)',(self.r/'src/lib.rs').read_text())


class FeedbackTests(unittest.IsolatedAsyncioTestCase):
    async def test_reverify_after_correction_and_do_not_repair_unknown(self):
        events=[]
        async def translate(n,f):events.append('translate');return 'initial'
        async def verify(a,n):
            events.append('verify:'+a)
            return {'schema_version':1,'items':[{'status':'DIFFERENT','counterexample':{'confirmed':True}}] if n==0 else [{'status':'UNKNOWN'}]}
        async def fix(a,f):events.append('repair');return 'corrected'
        result=await verification_cycle(translate,verify,fix)
        self.assertEqual(events,['translate','verify:initial','repair','verify:corrected'])
        self.assertEqual(result['repository_equivalence'],'UNKNOWN')
