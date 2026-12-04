"""Keep model credentials out of compiler, build-script and native-test processes."""
import os
SECRET_NAMES={'DEEPSEEK_API_KEY','OPENAI_API_KEY','C2RUST_VERIFIER_API_KEY'}
def register(name):
    if name:
        SECRET_NAMES.add(name)
def native_environment():
    return {k:v for k,v in os.environ.items() if k not in SECRET_NAMES}
