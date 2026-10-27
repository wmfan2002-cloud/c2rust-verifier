#include <stdint.h>
#ifndef DELTA
#error Provide the recorded build configuration
#endif
static uint64_t mask(void){return DELTA;}
uint64_t helper(uint64_t x){return x+mask();}
