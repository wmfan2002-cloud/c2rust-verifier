import unittest
import test_crate_contracts as fixtures
from automatch.extract import extract_pair
from automatch.buffer import proposals
from automatch.verify import verify_pair

class BufferVerificationTests(unittest.TestCase):
    setUp=fixtures.CargoContextTests.setUp
    def sources(self,c,r):
        (self.c/'original.c').write_text('#include <stdint.h>\n#include <stddef.h>\n'+c)
        (self.r/'src/operations.rs').write_text(r)
        cs,rs=extract_pair(self.c,self.r)
        self.cf=next(f.to_dict() for f in cs if f.name=='calculate')
        self.rf=next(f.to_dict() for f in rs if f.name=='compute')
    def check(self,name='run',bound=3):
        maps=proposals(self.cf,self.rf,bound)
        self.assertTrue(maps,(self.cf,self.rf))
        return verify_pair(self.cf,self.rf,maps[0],self.c,self.r,self.root/name,timeout_s=60)
    def test_readonly_xor_loop_all_bounded_lengths(self):
        self.sources('uint8_t calculate(const uint8_t *data, size_t len) {uint8_t x=0; for(size_t i=0;i<len;i++) x^=data[i];return x;}',
                     'fn compute(bytes:&[u8])->u8 {bytes.iter().fold(0,|a,b| a^b)}')
        result=self.check()
        self.assertEqual(result['status'],'PROVED_SCOPED',result)
        self.assertEqual([x['length'] for x in result['length_results']],[0,1,2,3])
        self.assertTrue(all(x['memory_safety']=='unsat' for x in result['length_results']))
    def test_changed_byte_operation_replays(self):
        self.sources('uint8_t calculate(const uint8_t *data, size_t len) {return len ? data[0] : 0;}',
                     'fn compute(bytes:&[u8])->u8 {if bytes.is_empty(){0}else{bytes[0]^1}}')
        result=self.check();self.assertEqual(result['status'],'DIFFERENT',result)
        self.assertTrue(result['counterexample']['confirmed']);self.assertEqual(result['counterexample']['buffer_length'],1)
    def test_c_out_of_bounds_not_excluded_from_domain(self):
        self.sources('uint8_t calculate(const uint8_t *data, size_t len) {return data[len];}',
                     'fn compute(bytes:&[u8])->u8 {0}')
        result=self.check(bound=1);self.assertEqual(result['status'],'UNKNOWN',result)
        self.assertTrue(any('safety' in (x['reason'] or '') for x in result['length_results']),result)
    def test_buffer_write_is_rejected(self):
        self.sources('uint8_t calculate(uint8_t *data, size_t len) {if(len){data[0]=0;}return 0;}',
                     'fn compute(bytes:&[u8])->u8 {0}')
        result=self.check(bound=1);self.assertEqual(result['status'],'UNKNOWN',result)
    def test_scalar_argument_and_explicit_rust_length(self):
        self.sources('uint8_t calculate(const uint8_t *data,size_t len,uint8_t key){return len?data[0]^key:key;}',
                     'fn compute(bytes:&[u8], n:usize, key:u8)->u8 {if n==0 {key} else {bytes[0]^key}}')
        result=self.check(bound=2);self.assertEqual(result['status'],'PROVED_SCOPED',result)
    def test_contract_override_is_not_silently_accepted(self):
        self.sources('uint8_t calculate(const uint8_t *data,size_t len){return 0;}',
                     'fn compute(bytes:&[u8])->u8 {0}')
        mapping=proposals(self.cf,self.rf,1)[0]
        result=verify_pair(self.cf,self.rf,mapping,self.c,self.r,self.root/'other',contract={'memory':'arbitrary'})
        self.assertEqual(result['status'],'UNKNOWN')
    def test_wide_little_endian_read(self):
        self.sources('uint32_t calculate(const uint8_t *data,size_t len){if(len<4)return 0;return (uint32_t)data[0]|((uint32_t)data[1]<<8)|((uint32_t)data[2]<<16)|((uint32_t)data[3]<<24);}',
                     'fn compute(bytes:&[u8])->u32 {if bytes.len()<4 {0} else {u32::from_le_bytes([bytes[0],bytes[1],bytes[2],bytes[3]])}}')
        result=self.check(bound=4);self.assertEqual(result['status'],'PROVED_SCOPED',result)
    def test_negative_offset_remains_unknown(self):
        self.sources('uint8_t calculate(const uint8_t *data,size_t len){return len?data[-1]:0;}',
                     'fn compute(bytes:&[u8])->u8 {0}')
        result=self.check(bound=1);self.assertEqual(result['status'],'UNKNOWN',result)
    def test_pipeline_finds_pointer_to_slice_with_different_arity(self):
        import argparse,json
        from automatch.pipeline import main
        self.sources('uint8_t calculate(const uint8_t *data,size_t len){return len?data[0]:0;}',
                     'fn compute(bytes:&[u8])->u8 {if bytes.is_empty(){0}else{bytes[0]}}')
        dest=self.root/'pipeline'
        self.assertEqual(main(['--project','buffer-test','--c-root',str(self.c),'--rust-root',str(self.r),'--out',str(dest),'--buffer-max-length','2','--timeout','60']),0)
        coverage=json.loads((dest/'verification-coverage.json').read_text())
        self.assertEqual(coverage['functions_with_bounded_buffer_proof'],1,coverage)
        self.assertEqual(coverage['functions_with_unrestricted_scalar_proof'],0,coverage)

    def test_nonnull_contract_handles_c_null_probe(self):
        self.sources('uint8_t calculate(const uint8_t *data,size_t len){if(data==0)return 200;return len?data[0]:0;}',
                     'fn compute(bytes:&[u8])->u8 {if bytes.is_empty(){0}else{bytes[0]}}')
        result=self.check(bound=1);self.assertEqual(result['status'],'PROVED_SCOPED',result)


class BufferIRSafetyTests(unittest.TestCase):
    def check(self,body,length=4):
        import tempfile
        from pathlib import Path
        from automatch.vendor.buffer_ir import verify_buffer
        ir='define i8 @f(ptr %p, i64 %i) {\n'+body+'\n}'
        with tempfile.TemporaryDirectory() as tmp:return verify_buffer(ir,ir,'f',length,1000,Path(tmp)/'query.smt2')
    def test_symbolic_index_guarded_by_mask(self):
        r=self.check('%j = and i64 %i, 3\n%q = getelementptr inbounds nuw i8, ptr %p, i64 %j\n%x = load i8, ptr %q, align 1\nret i8 %x')
        self.assertEqual(r['status'],'PROVED_SCOPED',r)
    def test_unbounded_index_cannot_prove_itself(self):
        r=self.check('%q = getelementptr inbounds i8, ptr %p, i64 %i\n%x = load i8, ptr %q, align 1\nret i8 %x')
        self.assertEqual(r['status'],'UNKNOWN',r);self.assertEqual(r['memory_safety_query'],'sat')
    def test_misaligned_access_and_range_metadata_are_refused(self):
        for body in ['%q = getelementptr inbounds i8, ptr %p, i64 1\n%x = load i8, ptr %q, align 2\nret i8 %x',
                     '%x = load i8, ptr %p, align 1, !range !0\nret i8 %x']:
            self.assertEqual(self.check(body)['status'],'UNKNOWN')

    def test_assume_must_hold_for_every_input(self):
        good=self.check('%ok = icmp ne ptr %p, null\ntail call void @llvm.assume(i1 %ok)\n%x = load i8, ptr %p, align 1\nret i8 %x')
        self.assertEqual(good['status'],'PROVED_SCOPED',good)
        bad=self.check('%x = load i8, ptr %p, align 1\n%ok = icmp ne i8 %x, 0\ntail call void @llvm.assume(i1 %ok)\nret i8 %x')
        self.assertEqual(bad['status'],'UNKNOWN',bad);self.assertEqual(bad['memory_safety_query'],'sat')
