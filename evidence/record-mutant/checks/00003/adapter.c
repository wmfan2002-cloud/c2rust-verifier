#include <stdint.h>
#include <stdbool.h>
#include "<WORKSPACE>/outputs/v07-evaluation/integration/record-mutant/verification/sources/c/original.c"
_Static_assert(__builtin_types_compatible_p(__typeof__(&reset_record), void (*)(Measurement *)), "record signature mismatch");
_Static_assert(__builtin_types_compatible_p(__typeof__(((Measurement*)0)->total), uint32_t), "record field type mismatch");
_Static_assert(__builtin_types_compatible_p(__typeof__(((Measurement*)0)->flags), uint8_t), "record field type mismatch");
uint8_t automatch_entry(uint8_t *logical) {
Measurement record;
__builtin_memcpy(&record.total, logical+0, 4);
__builtin_memcpy(&record.flags, logical+4, 1);
reset_record((Measurement *)(&record));
__builtin_memcpy(logical+0, &record.total, 4);
__builtin_memcpy(logical+4, &record.flags, 1);
return 0;
}
