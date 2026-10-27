"""Legacy wrapper emission is disabled.
Use automatch.verify.verify_pair for exact typed, compiler-checked adapters.
The previous narrowing casts and identical-operand struct adapter are not safe
verification boundaries and must not be used to generate proof obligations.
"""
def build_scalar_wrapper(*args, **kwargs):
    raise ValueError("Use automatch.verify.verify_pair: legacy untyped wrappers are disabled")

def build_struct_wrapper(*args, **kwargs):
    raise ValueError("Automatic struct/state relation checking is not implemented")
