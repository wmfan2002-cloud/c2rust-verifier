#include <stddef.h>
#include <stdint.h>
uint8_t digest(const uint8_t *data, size_t length) {
    uint8_t result = 0;
    for (size_t i = 0; i < length; ++i) result ^= data[i];
    return result;
}
