/* Authored contract regression fixture; not an external repository result. */
#include <stdint.h>
#include <stdbool.h>
typedef struct { uint32_t count; uint8_t tag; } Summary;
typedef struct { int32_t page; bool ready; } Empty;
Summary make_summary(uint32_t n, uint8_t t) {
    Summary value = {n ^ 7u, (uint8_t)(t ^ 3u)};
    return value;
}
Empty empty_result(void) {
    Empty value = {0, false};
    return value;
}
int32_t decode_digit(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    return -1;
}
