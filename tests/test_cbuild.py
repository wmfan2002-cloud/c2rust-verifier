import json
from pathlib import Path
import tempfile
import unittest
from automatch.cbuild import load
from automatch.extract import extract_pair
from automatch.verify import verify_pair
import test_crate_contracts as fixtures

class CompilationDatabaseTests(unittest.TestCase):
    setUp=fixtures.CargoContextTests.setUp
    def test_database_macro_preserved_in_extraction_and_proof(self):
        (self.c/'original.c').write_text('#include <stdint.h>\n#ifndef MASK\n#error Missing configuration\n#endif\nuint64_t calculate(uint64_t x){return x ^ MASK;}')
        database=self.c/'compile_commands.json'
        database.write_text(json.dumps([{'directory':str(self.c),'file':'original.c','arguments':['clang','-DMASK=7','-I.','-O3','-c','original.c','-o','x.o']}]))
        cfg=load(database,self.c,self.c);self.assertFalse(cfg['rejected'])
        cs,rs=extract_pair(self.c,self.r,compile_config=cfg['entries']);self.assertEqual(len(cs),1)
        cf=cs[0].to_dict();rf=next(f.to_dict() for f in rs if f.name=='compute')
        result=verify_pair(cf,rf,[{'c_arg':'x','rust_arg':'value'}],self.c,self.r,self.root/'proof',timeout_s=60)
        self.assertEqual(result['status'],'PROVED_SCOPED',result);self.assertIn('-DMASK=7',result['build_configuration']['c_flags'])
    def test_ambiguous_flags_and_unsafe_command_syntax_rejected(self):
        database=self.c/'compile_commands.json';base={'directory':str(self.c),'file':'original.c'}
        for commands in [['clang -DVALUE=1 -c original.c','clang -DVALUE=2 -c original.c'],['clang -Ofast -c original.c'],['clang -c original.c && touch unwanted']]:
            database.write_text(json.dumps([{**base,'command':c} for c in commands]));cfg=load(database,self.c,self.c)
            self.assertFalse(cfg['entries']);self.assertTrue(cfg['rejected'])
        self.assertFalse((self.c/'unwanted').exists())
    def test_relative_include_paths_rebased_to_snapshot(self):
        database=self.c/'compile_commands.json';database.write_text(json.dumps([{'directory':str(self.c),'file':'original.c','arguments':['clang','-I','inc','-c','original.c']}]))
        cfg=load(database,self.c,self.root/'snapshot');self.assertEqual(cfg['entries']['original.c'],['-I',str((self.root/'snapshot/inc').resolve())])
