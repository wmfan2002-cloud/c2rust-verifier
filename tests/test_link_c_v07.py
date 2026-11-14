import json
import unittest
import test_crate_contracts as fixtures
from automatch.extract import extract_pair
from automatch.verify import verify_pair

class LinkedCVerificationTests(unittest.TestCase):
    setUp=fixtures.CargoContextTests.setUp
    def sources(self,delta=3):
        (self.c/'original.c').write_text('#include <stdint.h>\nextern uint64_t helper(uint64_t);\nuint64_t calculate(uint64_t x){return helper(x)^7;}')
        (self.c/'helper.c').write_text('#include <stdint.h>\n#ifndef DELTA\n#define DELTA 3\n#endif\nuint64_t helper(uint64_t x){return x+DELTA;}')
        (self.r/'src/operations.rs').write_text('fn compute(value:u64)->u64 {value.wrapping_add('+str(delta)+') ^ 7}')
        cs,rs=extract_pair(self.c,self.r)
        return next(f.to_dict() for f in cs if f.name=='calculate'),next(f.to_dict() for f in rs if f.name=='compute')
    def verify(self,cf,rf,name):
        return verify_pair(cf,rf,[{'c_arg':'x','rust_arg':'value'}],self.c,self.r,self.root/name,timeout_s=60)
    def test_separate_translation_unit_helper_is_proved(self):
        cf,rf=self.sources();cf['auto_link']=False;single=self.verify(cf,rf,'single');self.assertEqual(single['status'],'UNKNOWN',single)
        cf['link_units']=[{'file':'original.c','flags':[]},{'file':'helper.c','flags':[]}]
        linked=self.verify(cf,rf,'linked');self.assertEqual(linked['status'],'PROVED_SCOPED',linked)
        self.assertTrue(linked['query_replay']['matches']);self.assertEqual(len(linked['build_configuration']['c_link']['units']),2)
    def test_per_unit_configuration_and_wrong_helper_difference(self):
        cf,rf=self.sources(delta=5);cf['link_units']=[{'file':'original.c','flags':[]},{'file':'helper.c','flags':['-DDELTA=5']}]
        self.assertEqual(self.verify(cf,rf,'equal')['status'],'PROVED_SCOPED')
        cf['link_units'][1]['flags']=['-DDELTA=6']
        result=self.verify(cf,rf,'different');self.assertEqual(result['status'],'DIFFERENT',result);self.assertTrue(result['counterexample']['confirmed'])
    def test_missing_reachable_external_stays_unknown(self):
        cf,rf=self.sources();(self.c/'helper.c').write_text('#include <stdint.h>\nextern uint64_t missing(uint64_t);\nuint64_t helper(uint64_t x){return missing(x);}')
        cf['link_units']=[{'file':'helper.c','flags':[]}]
        result=self.verify(cf,rf,'missing');self.assertEqual(result['status'],'UNKNOWN',result)
    def test_source_outside_snapshot_is_refused(self):
        cf,rf=self.sources();cf['link_units']=[{'file':'../outside.c','flags':[]}]
        result=self.verify(cf,rf,'outside');self.assertEqual(result['status'],'UNKNOWN',result)
    def test_pipeline_auto_links_compilation_database(self):
        from automatch.pipeline import main
        cf,rf=self.sources();db=self.c/'compile_commands.json'
        db.write_text(json.dumps([{'directory':str(self.c),'file':f,'arguments':['clang','-O2','-c',f]} for f in ['original.c','helper.c']]))
        out=self.root/'pipeline'
        status=main(['--project','multi-unit','--c-root',str(self.c),'--rust-root',str(self.r),'--compile-commands',str(db),'--out',str(out),'--timeout','60','--max-checks','12'])
        self.assertEqual(status,0)
        rows=json.loads((out/'results.json').read_text());self.assertEqual(next(r for r in rows if r['c_name']=='calculate')['status'],'PROVED_SCOPED_CANDIDATE')
