#include <stdint.h>
#include <stdbool.h>
#include "<WORKSPACE>/outputs/v07-evaluation/integration/linked-mutant/verification/sources/c/original.c"
_Static_assert(__builtin_types_compatible_p(__typeof__(&calculate), uint64_t (*)(uint64_t)), "C signature differs from inventory");
_Static_assert(sizeof(uint64_t) == sizeof(uint64_t), "alias width mismatch");
_Static_assert(__builtin_classify_type((uint64_t)0) == 1 && !__builtin_types_compatible_p(uint64_t, _Bool), "integer kind mismatch");
_Static_assert(((uint64_t)-1) > 0, "alias signedness mismatch");
_Static_assert(sizeof(uint64_t) == sizeof(uint64_t), "alias width mismatch");
_Static_assert(__builtin_classify_type((uint64_t)0) == 1 && !__builtin_types_compatible_p(uint64_t, _Bool), "integer kind mismatch");
_Static_assert(((uint64_t)-1) > 0, "alias signedness mismatch");
_Static_assert(sizeof(uint64_t) * __CHAR_BIT__ == 64, "integer width mismatch");
uint64_t automatch_entry(uint64_t arg0) { return calculate(arg0); }
