// The compiler builtins __builtin_clz, __builtin_clzl, __builtin_clzll,
// __builtin_ctz, __builtin_ctzl, __builtin_ctzll: an int, the number of
// leading or trailing zero bits of the argument converted to the builtin's
// unsigned parameter type; zero is undefined (clang's documentation).
#include <stdint.h>

int clz32(uint32_t x) { return __builtin_clz(x); }
int clz64(unsigned long x) { return __builtin_clzl(x); }
int clzll(unsigned long long x) { return __builtin_clzll(x); }
int ctz32(uint32_t x) { return __builtin_ctz(x); }
int ctz64(unsigned long x) { return __builtin_ctzl(x); }
int ctzll(unsigned long long x) { return __builtin_ctzll(x); }
// A signed argument is converted to unsigned first: -1 has no leading zeros.
int clz_signed(int x) { return __builtin_clz(x); }
// A narrow argument is converted (zero-extended) to unsigned int.
int clz_u8(uint8_t x) { return __builtin_clz(x); }
// A long argument to the int builtin is truncated to 32 bits.
int ctz_trunc(unsigned long x) { return __builtin_ctz(x); }
// A clz-based normalisation: the shift that brings the top set bit of a
// 64-bit value to bit 31.
int norm_shift(uint64_t x) {
  int shift = __builtin_clzl(x) - (8 * sizeof(long) - 32);
  return shift;
}
// The builtins in expressions beside other operations.
int bit_width(uint32_t x) { return x == 0 ? 0 : 32 - __builtin_clz(x); }
uint32_t lowest_bit(uint32_t x) { return x ? 1u << __builtin_ctz(x) : 0; }
int log2_floor(uint64_t x) { return 63 - __builtin_clzll(x); }
// The result overflows nothing but feeds a shift that may be undefined.
int one_shl(uint32_t x) { return 1 << __builtin_clz(x); }

// lhl-case: clz32 [1]
// lhl-case: clz32 [2147483648]
// lhl-case: clz32 [65536]
// lhl-case: clz32 [4294967295]
// lhl-case: clz32 [0]
// lhl-case: clz64 [1]
// lhl-case: clz64 [4294967296]
// lhl-case: clz64 [18446744073709551615]
// lhl-case: clz64 [0]
// lhl-case: clzll [255]
// lhl-case: clzll [0]
// lhl-case: ctz32 [1]
// lhl-case: ctz32 [2147483648]
// lhl-case: ctz32 [96]
// lhl-case: ctz32 [0]
// lhl-case: ctz64 [9223372036854775808]
// lhl-case: ctz64 [18446744073709551600]
// lhl-case: ctz64 [0]
// lhl-case: ctzll [4294967296]
// lhl-case: ctzll [0]
// lhl-case: clz_signed [-1]
// lhl-case: clz_signed [1]
// lhl-case: clz_signed [0]
// lhl-case: clz_u8 [255]
// lhl-case: clz_u8 [1]
// lhl-case: ctz_trunc [4294967296]
// lhl-case: ctz_trunc [4294967297]
// lhl-case: norm_shift [1]
// lhl-case: norm_shift [4294967295]
// lhl-case: norm_shift [4294967296]
// lhl-case: norm_shift [18446744073709551615]
// lhl-case: norm_shift [0]
// lhl-case: bit_width [0]
// lhl-case: bit_width [1]
// lhl-case: bit_width [4294967295]
// lhl-case: lowest_bit [0]
// lhl-case: lowest_bit [12]
// lhl-case: lowest_bit [2147483648]
// lhl-case: log2_floor [1]
// lhl-case: log2_floor [1000000]
// lhl-case: log2_floor [0]
// lhl-case: one_shl [1]
// lhl-case: one_shl [2]
// lhl-case: one_shl [0]
