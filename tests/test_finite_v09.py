"""Source-bound domains, error tags and safe external crate instrumentation."""
import copy
from pathlib import Path
import tempfile
import unittest
from automatch.extract import extract_pair
from automatch.finite_contracts import proposals, validate_sources
from automatch.verify import verify_pair


class FiniteTests(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory();self.addCleanup(self.temp.cleanup)
        self.root=Path(self.temp.name);self.c=self.root/'c';self.r=self.root/'rust'
        self.c.mkdir();(self.r/'src').mkdir(parents=True)
        (self.r/'Cargo.toml').write_text('[package]\nname="finite_fixture"\nversion="0.1.0"\nedition="2021"\n')
        (self.r/'src/lib.rs').write_text('#![forbid(unsafe_code)]\nmod operations;\n')

    def source(self,c,r):
        (self.c/'original.c').write_text('#include <stdint.h>\n'+c)
        (self.r/'src/operations.rs').write_text(r)
        cs,rs=extract_pair(self.c,self.r)
        self.cf=next(f.to_dict() for f in cs if f.name=='calculate')
        self.rf=next(f.to_dict() for f in rs if f.name=='compute')

    def run_relation(self,m,index=0):
        return verify_pair(self.cf,self.rf,m,self.c,self.r,self.root/('proof'+str(index)),timeout_s=90)

    def test_enums_complete_domain_and_forbid_unsafe(self):
        self.source('typedef enum {RED=2,BLUE=7,GREEN=11} Color; Color calculate(Color x){return x==RED?BLUE:x==BLUE?GREEN:RED;}',
                    'enum Shade{A=2,B=7,C=11} fn compute(x:Shade)->Shade{match x{Shade::A=>Shade::B,Shade::B=>Shade::C,Shade::C=>Shade::A}}')
        m=proposals(self.cf,self.rf,self.c,self.r)[0]
        self.assertEqual([v['value'] for v in m['inputs'][0]['variants']],[2,7,11])
        result=self.run_relation(m);self.assertEqual(result['status'],'PROVED_SCOPED',result)
        self.assertTrue(result['build_configuration']['cargo']['unsafe_restrictions_preserved'])
        self.assertIn('forbid(unsafe_code)',(self.root/'proof0/crate-source/src/lib.rs').read_text())
        forged=copy.deepcopy(self.cf);forged['enum_types']['Color'].pop()
        with self.assertRaisesRegex(ValueError,'enum inventory'):validate_sources(forged,self.rf,self.c,self.r)

    def test_result_error_not_silently_discarded(self):
        self.source('uint8_t calculate(uint8_t x){return x==0?15:x==1?7:x==2?3:1;}',
                    'fn compute(x:u8)->Result<u8,()>{match x{0=>Ok(15),1=>Ok(7),2=>Ok(3),3=>Ok(1),_=>Err(())}}')
        ms=proposals(self.cf,self.rf,self.c,self.r)
        self.assertEqual(len(ms),2)
        full=self.run_relation(ms[0]);restricted=self.run_relation(ms[1],1)
        self.assertEqual(full['status'],'DIFFERENT',full)
        self.assertTrue(full['counterexample']['confirmed'])
        self.assertEqual(restricted['status'],'PROVED_SCOPED',restricted)
        self.assertIn('caller_satisfaction_unproved',restricted['contract']['domain'])

    def test_unicode_byte_contract_and_high_byte_bug(self):
        self.source('uint32_t calculate(char x){return (unsigned char)x;}',
                    'fn compute(x:char)->u32{if x as u32==255{254}else{x as u32}}')
        result=self.run_relation(proposals(self.cf,self.rf,self.c,self.r)[0])
        self.assertEqual(result['status'],'DIFFERENT',result)
        self.assertEqual(result['counterexample']['input_bits'],[255])

    def test_fabricated_body_and_large_enum_refused(self):
        self.source('uint32_t calculate(char x){return (unsigned char)x;}', 'fn compute(x:char)->u32{x as u32}')
        forged=copy.deepcopy(self.rf);forged['body']='{0}'
        with self.assertRaisesRegex(ValueError,'inventory'):validate_sources(self.cf,forged,self.c,self.r)
        self.source('typedef enum {BIG=4294967296ULL} E; E calculate(E x){return x;}',
                    'enum E{Big=4294967296} fn compute(x:E)->E{x}')
        self.assertEqual(proposals(self.cf,self.rf,self.c,self.r),[])

