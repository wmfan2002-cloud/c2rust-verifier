import asyncio
from pathlib import Path
import sys
from automatch.integration import post_translation_verify

root = Path(__file__).parent / 'examples/structural'
result = asyncio.run(post_translation_verify(c_root=root/'c', rust_root=root/'rust',
                    out=Path(sys.argv[1]), project='integration-self-test', llm=False,
                    k=4, max_functions=3, max_checks=30, check_timeout_s=30))
print(result)
sys.exit(0 if result['run_status'] == 'completed' else 1)
