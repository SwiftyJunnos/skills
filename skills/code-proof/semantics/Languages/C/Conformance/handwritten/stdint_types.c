// The exact-width types of <stdint.h> and size_t of <stddef.h> are the
// integer types the pinned target's headers make them (uint8_t unsigned char,
// int64_t long, size_t unsigned long, ...); __int128_t and __uint128_t are the
// compiler's names of the 128-bit types; the headers' limit macros.
#include <stddef.h>
#include <stdint.h>

uint8_t u8(int x) { return x; }
uint16_t u16(int x) { return x; }
uint32_t u32(int64_t x) { return x; }
uint64_t u64(int64_t x) { return x; }
int8_t i8(int x) { return (int8_t)x; }
int16_t i16(int x) { return (int16_t)x; }
int32_t i32add(int32_t a, int32_t b) { return a + b; }
int64_t i64mul(int64_t a, int64_t b) { return a * b; }
uint64_t limits(int i) {
  uint64_t r = 0;
  if (i == 0) r = UINT64_MAX;
  if (i == 1) r = (uint64_t)INT64_MIN;
  if (i == 2) r = UINT32_MAX + 1;
  if (i == 3) r = SIZE_MAX;
  if (i == 4) r = (uint64_t)INT8_MIN;
  if (i == 5) r = UINT64_C(18446744073709551615);
  return r;
}
__uint128_t wide(uint64_t a, uint64_t b) { return (__uint128_t)a * b; }
__int128_t swide(int64_t a, int64_t b) { return (__int128_t)a * b; }

// lhl-case: u8 [257]
// lhl-case: u16 [-1]
// lhl-case: u32 [4294967296]
// lhl-case: u64 [-1]
// lhl-case: i8 [128]
// lhl-case: i16 [32768]
// lhl-case: i32add [2147483647,1]
// lhl-case: i64mul [3037000500,3037000500]
// lhl-case: i64mul [3037000499,3037000499]
// lhl-case: limits [0]
// lhl-case: limits [1]
// lhl-case: limits [2]
// lhl-case: limits [3]
// lhl-case: limits [4]
// lhl-case: limits [5]
// lhl-case: wide [18446744073709551615,18446744073709551615]
// lhl-case: swide [-9223372036854775808,-9223372036854775808]
// lhl-case: swide [-9223372036854775808,9223372036854775807]
