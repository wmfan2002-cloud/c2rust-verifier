"""Metric population, Rust test-protocol parsing and Cargo-process isolation."""
import importlib.util
import json
import os
from pathlib import Path
import signal
import subprocess
import tempfile
import unittest
from unittest import mock


_SPEC = importlib.util.spec_from_file_location(
    'translation_metrics_v08', Path(__file__).resolve().parents[1]/'scripts/evaluate_translation_metrics.py')
metrics = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(metrics)


def summary(passed=0, failed=0, ignored=0, measured=0, filtered=0, status=None):
    return (f"test result: {status or ('FAILED' if failed else 'ok')}. {passed} passed; "
            f"{failed} failed; {ignored} ignored; {measured} measured; "
            f"{filtered} filtered out; finished in 0.01s\n")


class RustTestCaseParsingTests(unittest.TestCase):
    def test_zero_tests_are_not_strict_project_success(self):
        result=metrics.parse_test_results(summary(),0)
        self.assertFalse(result['strict_local_project_pass'])
        self.assertIsNone(result['reported_case_pass_fraction'])
        self.assertEqual(result['status'],'ZERO_SCORED_TEST_CASES')

    def test_multiple_binaries_and_doc_tests_sum_case_counts_once(self):
        text='running 2 tests\ntest first ... ok\ntest second ... ok\n'+summary(2)
        text+='Doc-tests example\nrunning 1 test\n'+summary(1)
        text+='running 0 tests\n'+summary()
        result=metrics.parse_test_results(text,0)
        self.assertEqual(result['passed'],3)
        self.assertEqual(result['completed_summary_count'],3)
        self.assertEqual(result['scored_cases'],3)
        self.assertTrue(result['strict_local_project_pass'])
        self.assertIsNone(result['assertion_pass_fraction'])

    def test_passing_with_ignored_is_explicitly_non_strict(self):
        result=metrics.parse_test_results(summary(4,ignored=2),0)
        self.assertFalse(result['strict_local_project_pass'])
        self.assertEqual(result['status'],'PASSED_WITH_EXCLUDED_CASES')
        self.assertEqual(result['ignored'],2)
        self.assertEqual(result['reported_case_pass_fraction'],1.0)

    def test_filtered_and_measured_cases_do_not_inflate_strict_pass(self):
        for text in [summary(3,filtered=1),summary(3,measured=1)]:
            result=metrics.parse_test_results(text,0)
            self.assertFalse(result['strict_local_project_pass'])
            self.assertEqual(result['scored_cases'],3)

    def test_failures_and_incomplete_process_are_never_strict(self):
        result=metrics.parse_test_results(summary(3,1),101)
        self.assertFalse(result['strict_local_project_pass'])
        self.assertEqual(result['reported_case_pass_fraction'],0.75)
        self.assertEqual(result['failed'],1)
        for code,timeout in [(101,False),(0,True)]:
            partial=metrics.parse_test_results(summary(2),code,timeout)
            self.assertFalse(partial['strict_local_project_pass'])
            self.assertEqual(partial['status'],'TEST_COMMAND_FAILED_OR_INCOMPLETE')

    def test_unfinished_harness_produces_no_invented_results(self):
        result=metrics.parse_test_results('running 4 tests\ntest first ... ok\n',101)
        self.assertEqual(result['scored_cases'],0)
        self.assertIsNone(result['reported_case_pass_fraction'])


class BenchmarkMetricTests(unittest.TestCase):
    def row(self,name,build=0,text=None,test_code=0,integrity=True):
        return {'project':name,'original_source_unchanged':integrity,
                'build':{'returncode':build,'timed_out':False},
                'test_results':metrics.parse_test_results(summary(2) if text is None else text,test_code)}

    def test_missing_and_unmeasured_projects_stay_in_eleven_denominator(self):
        result=metrics.aggregate_metrics([self.row('bzip2')])
        self.assertEqual(result['benchmark_projects'],11)
        self.assertEqual(result['build_rate']['numerator'],1)
        self.assertEqual(result['build_rate']['denominator'],11)
        self.assertEqual(result['strict_local_test_project_rate']['numerator'],1)
        self.assertEqual(result['strict_local_test_project_rate']['denominator'],11)

    def test_ignored_zero_failure_and_integrity_populations_are_separate(self):
        rows=[self.row('bzip2'),self.row('xxhash',text=summary(3,ignored=1)),
              self.row('onetrueawk',build=101,text=summary(1,1),test_code=101),
              self.row('csyncmers',text=summary()),
              self.row('kd3',integrity=False)]
        result=metrics.aggregate_metrics(rows)
        self.assertEqual(result['build_rate']['numerator'],3)
        self.assertEqual(result['strict_local_test_project_rate']['numerator'],1)
        self.assertEqual(result['projects_passing_with_excluded_test_cases'],1)
        cases=result['reported_test_cases']
        self.assertEqual((cases['passed'],cases['failed'],cases['ignored']),(6,1,1))
        self.assertEqual(cases['pass_fraction'],6/7)

    def test_unavailable_paper_metrics_are_null_not_proxies(self):
        result=metrics.aggregate_metrics([])
        for name,item in result['unavailable'].items():
            with self.subTest(metric=name):
                self.assertIsNone(item['value'])
                self.assertTrue(item['reason'])
        self.assertIsNone(result['reported_test_cases']['pass_fraction'])
        self.assertIn('AST_safe_code_fraction',result['unavailable'])
        self.assertIn('paper_assertion_pass_rate',result['unavailable'])


class DiagnosticAndProcessTests(unittest.TestCase):
    def test_compiler_and_clippy_warnings_are_separate_and_deduplicated(self):
        def diagnostic(code,message):
            return json.dumps({'reason':'compiler-message','message':{
                'level':'warning','code':{'code':code},'message':message,
                'spans':[{'file_name':'src/lib.rs','line_start':1,'column_start':2,
                          'line_end':1,'column_end':3,'is_primary':True}]}})+'\n'
        source=Path('/tmp/source')
        rust=diagnostic('unused_variables','unused variable')
        clippy=diagnostic('clippy::needless_return','unneeded return statement')
        records=metrics.compiler_diagnostics(rust,'build',source)
        records+=metrics.compiler_diagnostics(rust+clippy,'clippy',source)
        unique=metrics.deduplicate_diagnostics(records)
        self.assertEqual(len(unique),2)
        self.assertEqual({d['family'] for d in unique},{'compiler','clippy'})
        compiler=next(d for d in unique if d['family']=='compiler')
        self.assertEqual(compiler['occurrences'],2)
        self.assertEqual(compiler['stages'],['build','clippy'])

    def test_missing_dev_dependency_is_not_a_code_bug(self):
        text='error: no matching package named `half` found\nrequired by criterion\nnote: offline mode'
        result=metrics.diagnose({'returncode':101},text,'build',[])
        self.assertEqual(result,'dependency_or_offline_resolution_failure')

    def test_timeout_kills_and_waits_for_process_group(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory=Path(temporary)
            process=mock.Mock(pid=12345)
            process.wait.side_effect=[subprocess.TimeoutExpired(['cargo','test'],1),-9]
            with mock.patch.object(metrics.subprocess,'Popen',return_value=process) as popen, \
                 mock.patch.object(metrics.os,'killpg') as killpg:
                record=metrics.run_command(['cargo','test'],directory,directory/'test.log',1)
            self.assertTrue(record['timed_out'])
            self.assertEqual(record['returncode'],-9)
            self.assertEqual(process.wait.call_count,2)
            if os.name=='posix':
                killpg.assert_called_once_with(12345,signal.SIGKILL)
                self.assertTrue(popen.call_args.kwargs['start_new_session'])
            else:
                process.kill.assert_called_once()
            self.assertEqual(record['log_sha256'],metrics.digest(directory/'test.log'))

    def test_interrupt_still_cleans_up_process(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory=Path(temporary)
            process=mock.Mock(pid=12345)
            process.wait.side_effect=[KeyboardInterrupt(),-9]
            with mock.patch.object(metrics.subprocess,'Popen',return_value=process), \
                 mock.patch.object(metrics.os,'killpg') as killpg:
                with self.assertRaises(KeyboardInterrupt):
                    metrics.run_command(['cargo','test'],directory,directory/'test.log',1)
            self.assertEqual(process.wait.call_count,2)
            if os.name=='posix':
                killpg.assert_called_once_with(12345,signal.SIGKILL)


class CopiedProjectTests(unittest.TestCase):
    def test_cargo_runs_on_unchanged_copy_and_records_created_lock(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory=Path(temporary);dataset=directory/'dataset'
            source=dataset/'bzip2'/'rust'
            (source/'.cargo').mkdir(parents=True)
            (source/'Cargo.toml').write_text('[package]\nname="example"\nversion="0.1.0"\nedition="2021"\n')
            (source/'.cargo/config.toml').write_text('[build]\njobs=1\n')
            (source/'target').mkdir();(source/'target/ignored').write_text('not source')
            before=metrics.source_manifest(source)
            out=directory/'out';out.mkdir()
            commands=[]
            def run(argv,cwd,log,timeout):
                commands.append(argv)
                self.assertNotEqual(cwd,source)
                self.assertEqual((cwd/'.cargo/config.toml').read_text(),'[build]\njobs=1\n')
                self.assertFalse((cwd/'target').exists())
                (cwd/'Cargo.lock').write_text('# created by mocked Cargo\n')
                log.write_text(summary(2) if argv[1]=='test' else '')
                return {'argv':argv,'returncode':0,'timed_out':False,'log':log.name}
            with mock.patch.object(metrics,'run_command',side_effect=run):
                result=metrics.evaluate_project('bzip2',[dataset],out,'cargo',120,True)
            self.assertEqual([command[1] for command in commands],['build','test'])
            self.assertTrue(all('--offline' in command for command in commands))
            self.assertEqual(metrics.source_manifest(source),before)
            self.assertTrue(result['original_source_unchanged'])
            self.assertEqual(result['copied_source_changes']['added'],['Cargo.lock'])
            self.assertTrue(result['test_results']['strict_local_project_pass'])

    def test_missing_project_is_reported_without_changing_population(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory=Path(temporary);out=directory/'out';out.mkdir()
            result=metrics.evaluate_project('bzip2',[directory],out,'cargo',120,False)
            self.assertEqual(result['diagnosis'],'missing_or_ambiguous_dataset')
            self.assertEqual(metrics.aggregate_metrics([result])['build_rate']['denominator'],11)


if __name__=='__main__':
    unittest.main()
