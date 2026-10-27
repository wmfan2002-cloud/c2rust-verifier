#include <stdint.h>
typedef struct { uint32_t total; uint8_t flags; } Measurement;
uint32_t update_record(Measurement *state, uint32_t increment) {
    state->total += increment;
    state->flags ^= 3;
    return state->total;
}
uint32_t read_record(const Measurement *state) {
    return state->total ^ state->flags;
}
void reset_record(Measurement *state) {
    state->total = 0;
    state->flags = 0;
}
