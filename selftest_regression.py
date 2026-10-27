import json
from pathlib import Path
import sys
import unittest

suite = unittest.defaultTestLoader.discover(str(Path(__file__).parent / 'tests'))
result = unittest.TextTestRunner(verbosity=2).run(suite)
record = {'run': result.testsRun, 'passed': result.testsRun - len(result.failures) - len(result.errors) - len(result.skipped),
          'failures': len(result.failures), 'errors': len(result.errors), 'skipped': len(result.skipped),
          'successful': result.wasSuccessful()}
Path(sys.argv[1]).write_text(json.dumps(record, indent=2) + '\n')
sys.exit(0 if result.wasSuccessful() and not result.skipped else 1)
