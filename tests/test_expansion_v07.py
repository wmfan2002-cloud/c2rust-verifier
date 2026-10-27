import importlib.util
from pathlib import Path
from types import SimpleNamespace
import unittest
from unittest.mock import patch
import test_memory as fixtures
from automatch.verify import verify_pair

class ExpandedInterfacesTests(unittest.TestCase):
    setUp=fixtures.MemoryVerificationTests.setUp
    sources=fixtures.MemoryVerificationTests.sources
    check=fixtures.MemoryVerificationTests.check
    def test_four_disjoint_regions(self):
        self.sources('void calculate(uint8_t *out,const uint8_t *a,const uint8_t *b,const uint8_t *c,size_t n){for(size_t i=0;i<n;i++)out[i]=a[i]^b[i]^c[i];}',
                     'fn compute(out:&mut [u8],a:&[u8],b:&[u8],c:&[u8]){for i in 0..out.len(){out[i]=a[i]^b[i]^c[i];}}')
        r=self.check(bound=1);self.assertEqual(r['status'],'PROVED_SCOPED',r);self.assertEqual(len(r['observation_contract']['memory']['regions']),4)


class NewIntegerContractTests(unittest.TestCase):
    def test_truncation_flags_are_checked(self):
        from automatch.vendor.verify_ir import verify
        for flag,mask in [('nuw',255),('nsw',127)]:
            head='define i8 @f(i32 %x) {\n'
            good=head+f'%a = and i32 %x, {mask}\n%b = trunc {flag} i32 %a to i8\nret i8 %b\n}}'
            bad=head+f'%b = trunc {flag} i32 %x to i8\nret i8 %b\n}}'
            self.assertEqual(verify(good,good,'f')['status'],'PROVED_SCOPED')
            self.assertEqual(verify(bad,bad,'f')['status'],'UNKNOWN')
    def test_scalar_default_bound_and_legacy_contract(self):
        from automatch.contracts import validate,PURE
        self.assertEqual(validate()['termination']['block_repeat_bound'],16)
        self.assertEqual(validate(PURE)['termination'],'acyclic_compiled_body')
        self.assertEqual(validate(loop_bound=7)['termination']['block_repeat_bound'],7)
        with self.assertRaises(ValueError):validate(loop_bound=0)

class DistributionOptionsTests(unittest.TestCase):
    def test_compile_database_cli_option_uses_hyphens(self):
        import tempfile
        root=Path(__file__).resolve().parents[1]
        path=root/'work/single-file/launcher.py'
        if not path.is_file():path=root/'distribution_cli.py'
        self.assertTrue(path.is_file())
        spec=importlib.util.spec_from_file_location('distribution_launcher',path);module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
        with tempfile.TemporaryDirectory() as tmp:
            p=Path(tmp);db=p/'compile_commands.json';db.write_text('[]')
            args=SimpleNamespace(c_root=p,rust_root=p,project='sample',llm=False,coverage=None,provenance=None,contract=None,compile_commands=db,cargo_manifest=None,cargo_package=None,cargo_profile='release',candidate_pool=256,buffer_max_length=3,memory_max_elements=3,loop_bound=16,cargo_feature=[],no_default_features=False,c_flag=[],k=1,max_functions=1,max_checks=1,max_agent_calls=0,rounds=1,permutations=1,timeout=1,model='unused',base_url='https://example.invalid',api_key_env='UNUSED',api_timeout=1,c_link_mode='auto',no_records=False)
            with patch.object(module,'execute',return_value=2) as execute:
                module.project_run(args,p,p)
            command=execute.call_args.args[0]
            self.assertIn('--compile-commands',command);self.assertNotIn('--compile_commands',command)
