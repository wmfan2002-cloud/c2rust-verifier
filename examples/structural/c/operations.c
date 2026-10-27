#include <stdint.h>
uint64_t pack_words(uint64_t high, uint64_t low) {
    return (high << 32) | low;
}
uint64_t rotate_byte(uint64_t value) {
    return (value >> 8) | (value << 56);
}
uint64_t flip_upper_bit(uint64_t value) {
    return value ^ (UINT64_C(1) << 48);
}
