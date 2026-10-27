import json
from pathlib import Path
import tempfile
import unittest
from automatch.extract import extract_pair
from automatch.verify import verify_pair
from automatch.contracts import validate, PURE
from automatch.diagnostics import diagnose,coverage

class ContractDiagnosisTests(unittest.TestCase):
    def test_memory_contract_cannot_be_silently_ignored(self):
        c={**PURE,'memory':{'policy':'compare_final_heap'}}
        with self.assertRaisesRegex(ValueError,'unsupported contract'):validate(c)
    def test_difference_cannot_establish_wrong_match_or_bug(self):
        d=diagnose({'status':'DIFFERENT','counterexample':{'confirmed':True}})
        self.assertEqual(d['translation_identity'],'unestablished')
        self.assertIn('incorrect_correspondence',d['possible_causes'])
    def test_inventory_denominator_includes_budget_exclusions(self):
        r=coverage([{'c_entry':'a','c_name':'a','status':'UNKNOWN','attempts':[]}],[])
        self.assertEqual(r['functions_in_inventory'],1);self.assertEqual(r['functions_attempted'],0)
        self.assertEqual(r['scoped_candidate_coverage'],0);self.assertIsNone(r['test_coverage'])

class CargoContextTests(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory();self.addCleanup(self.tmp.cleanup)
        self.root=Path(self.tmp.name);self.c=self.root/'c';self.r=self.root/'rust'
        self.c.mkdir();(self.r/'src').mkdir(parents=True);(self.r/'helper/src').mkdir(parents=True)
        (self.c/'original.c').write_text('#include <stdint.h>\nuint64_t calculate(uint64_t x) { return x ^ 7; }')
        (self.r/'Cargo.toml').write_text('[package]\nname="fixture"\nversion="0.1.0"\nedition="2021"\n[features]\ndefault=[]\nchanged=[]\n[dependencies]\nhelper={path="helper"}\n')
        (self.r/'helper/Cargo.toml').write_text('[package]\nname="helper"\nversion="0.1.0"\nedition="2021"\n')
        (self.r/'helper/src/lib.rs').write_text('#[inline]\npub fn mask() -> u64 {7}')
        (self.r/'src/lib.rs').write_text('mod operations;\n')
        (self.r/'src/operations.rs').write_text('fn compute(value:u64)->u64 { if cfg!(feature="changed") { value } else { value ^ helper::mask() } }')
        cs,rs=extract_pair(self.c,self.r)
        self.cf=cs[0].to_dict();self.rf=next(x.to_dict() for x in rs if x.name=='compute')
    def verify(self,name,config=None):
        return verify_pair(self.cf,self.rf,[{'c_arg':'x','rust_arg':'value'}],self.c,self.r,self.root/name,timeout_s=60,crate_config=config)
    def test_complete_crate_and_dependency_proof(self):
        original=(self.r/'src/operations.rs').read_bytes()
        result=self.verify('equal')
        self.assertEqual(result['status'],'PROVED_SCOPED',result)
        self.assertEqual(result['build_configuration']['cargo']['package'],'fixture')
        self.assertEqual(original,(self.r/'src/operations.rs').read_bytes())
    def test_cargo_feature_changes_verified_behavior(self):
        result=self.verify('changed',{'features':['changed']})
        self.assertEqual(result['status'],'DIFFERENT',result)
        self.assertTrue(result['counterexample']['confirmed'])
    def test_inactive_module_is_unknown(self):
        (self.r/'src/lib.rs').write_text('#[cfg(feature="changed")] mod operations;')
        result=self.verify('inactive')
        self.assertEqual(result['status'],'UNKNOWN',result)
    def test_missing_dependency_is_build_failure(self):
        (self.r/'Cargo.toml').write_text((self.r/'Cargo.toml').read_text().replace('path="helper"','path="missing"'))
        result=self.verify('missing')
        self.assertEqual(result['status'],'UNKNOWN',result)
        self.assertEqual(result['diagnosis']['category'],'build_or_configuration')
        self.assertEqual(result['diagnosis']['detail'],'dependency_resolution',result)
        self.assertIn('evidence_log',result['diagnosis'])
    def test_local_cargo_configuration_is_honored(self):
        (self.r/'.cargo').mkdir()
        (self.r/'.cargo/config.toml').write_text('[build]\nrustflags=["--cfg", "custom_mode"]')
        path=self.r/'src/operations.rs'
        path.write_text(path.read_text().replace('feature="changed"','custom_mode'))
        cs,rs=extract_pair(self.c,self.r)
        self.rf=next(x.to_dict() for x in rs if x.name=='compute')
        result=self.verify('config')
        self.assertEqual(result['status'],'DIFFERENT',result)

class IndexedRetrievalTests(unittest.TestCase):
    def test_bounded_retrieval_retains_distinctive_candidate(self):
        from automatch.correspondence import CandidateIndex
        def fn(i,body):return {'name':'f'+str(i),'file':str(i)+'.rs','line':1,'params':[{'name':'x'}],'body':body}
        inventory=[fn(i,'x') for i in range(1000)]+[fn(1000,'x ^ 78123')]
        selected,info=CandidateIndex(inventory,16).retrieve(fn('c','x ^ 78123'))
        self.assertEqual(len(selected),16);self.assertTrue(info['capped'])
        self.assertIn('f1000',[f['name'] for f in selected]);self.assertFalse(info['absence_of_match_proved'])
