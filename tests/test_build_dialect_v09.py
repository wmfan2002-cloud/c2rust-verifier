"""Prevent extraction/build dialect drift from invalidating POSIX/GNU source."""
import unittest
import test_workflow_v09 as fixtures
from automatch.extract import extract_pair
from automatch.finite_contracts import proposals
from automatch.verify import verify_pair

class DialectTests(unittest.TestCase):
    setUp=fixtures.WorkflowTests.setUp
    def test_compiler_default_preserved_for_finite_contract(self):
        (self.c/'main.c').write_text('#ifdef __STRICT_ANSI__\n#error Original source requires compiler extensions\n#endif\nunsigned char calculate(unsigned char x){return x & 3;}')
        (self.r/'src/lib.rs').write_text('fn compute(x:u8)->Result<u8,()>{Ok(x & 3)}')
        cs,rs=extract_pair(self.c,self.r)
        c,r=cs[0].to_dict(),rs[0].to_dict()
        m=proposals(c,r,self.c,self.r)[0]
        result=verify_pair(c,r,m,self.c,self.r,self.root/'default',60)
        self.assertEqual(result['status'],'PROVED_SCOPED',result)
        strict=verify_pair(c,r,m,self.c,self.r,self.root/'strict',60,c_flags=['-std=c11'])
        self.assertEqual(strict['status'],'UNKNOWN',strict)
        self.assertIn('re-extraction build failed',strict['reason'])

    def test_explicit_standard_preserved_for_linked_units(self):
        (self.c/'main.c').write_text('unsigned helper(unsigned); unsigned calculate(unsigned x){return helper(x);}')
        (self.c/'helper.c').write_text('#ifdef __STRICT_ANSI__\n#define STEP 1\n#else\n#define STEP 2\n#endif\nunsigned helper(unsigned x){return x+STEP;}')
        (self.r/'src/lib.rs').write_text('fn compute(x:u32)->u32{x.wrapping_add(1)}')
        cs,rs=extract_pair(self.c,self.r);c=next(x.to_dict() for x in cs if x.name=='calculate');r=rs[0].to_dict()
        c['link_units']=[{'file':'helper.c','flags':['-std=c11']}]
        result=verify_pair(c,r,[{'c_arg':'x','rust_arg':'x'}],self.c,self.r,self.root/'explicit',60)
        self.assertEqual(result['status'],'PROVED_SCOPED',result)
