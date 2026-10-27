#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include <stdlib.h>
void mix_bytes(uint8_t *p,size_t n,uint8_t k){for(size_t i=0;i<n;i++)p[i]^=k;}
int32_t sum_words(const int16_t *p,size_t n){int32_t s=0;for(size_t i=0;i<n;i++)s+=p[i];return s;}
uint32_t first_word(const uint32_t *p,size_t n){return n?p[0]:0;}
void copy_words(uint16_t *dst,const uint16_t *src,size_t n){memcpy(dst,src,n*sizeof(uint16_t));}
void fill_bytes(uint8_t *p,size_t n,uint8_t v){memset(p,v,n);}
void increment_ref(uint32_t *p,uint32_t delta){*p+=delta;}
uint32_t toggle_word(uint64_t *p){*p^=123;return 1;}
uint64_t masked_shift(uint64_t x,uint64_t n){return x>>(n&63);}
uint32_t count_bits(uint32_t x){return __builtin_popcount(x);}
uint32_t safe_div(uint32_t x,uint32_t y){return x/(y|1);}
void swap_words(uint32_t *a,uint32_t *b){uint32_t t=*a;*a=*b;*b=t;}
void conditional_write(uint32_t *p,uint8_t flag){if(flag)*p=9;}
/* Deliberately unsupported functions stay in the denominator. */
struct Pair {uint32_t a;uint32_t b;};
uint32_t struct_total(struct Pair *p){return p->a+p->b;}
void *create_buffer(size_t n){return malloc(n);}
