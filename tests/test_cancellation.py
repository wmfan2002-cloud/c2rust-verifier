import os,signal,subprocess,sys,tempfile,time,unittest
from pathlib import Path

@unittest.skipUnless(os.name=='posix','requires POSIX signals')
class CancellationTests(unittest.TestCase):
    def test_pipeline_sigterm_reaps_worker_in_separate_session(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);pidfile=root/'worker.pid';log=root/'child.log'
            worker='import os,time; from pathlib import Path; Path('+repr(str(pidfile))+').write_text(str(os.getpid())); time.sleep(60)'
            driver='\n'.join(['import sys','from pathlib import Path','from unittest.mock import patch','from automatch.pipeline import main','from automatch.verify import _execute',"with patch('automatch.pipeline.run', side_effect=lambda args: _execute([sys.executable,'-c',"+repr(worker)+"],60,Path("+repr(str(log))+"))):", "    sys.exit(main(['--project','cancel','--c-root','unused','--rust-root','unused','--out','unused']))"])
            process=subprocess.Popen([sys.executable,'-c',driver],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
            child=None
            try:
                for _ in range(50):
                    if pidfile.exists():break
                    time.sleep(.05)
                self.assertTrue(pidfile.exists(),'worker failed to start')
                child=int(pidfile.read_text());process.send_signal(signal.SIGTERM)
                self.assertEqual(process.wait(timeout=5),130)
                with self.assertRaises(ProcessLookupError):os.kill(child,0)
            finally:
                if process.poll() is None:process.kill();process.wait()
                if child:
                    try:os.kill(child,signal.SIGKILL)
                    except ProcessLookupError:pass
if __name__=='__main__':unittest.main()
