#include <stdint.h>
extern uint64_t helper(uint64_t);
static uint64_t mask(void){return 7;}
uint64_t calculate(uint64_t x){return helper(x)^mask();}
