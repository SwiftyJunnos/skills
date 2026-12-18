// Fixed-width integer types (<cstdint>, <cstddef>), unsigned wraparound,
// narrow integer promotion, and compound assignment on narrow types.
#include <cstdint>
#include <cstddef>

int8_t add_i8(int8_t a, int8_t b) {
  int8_t x = a;
  x += b;
  return x;
}

uint8_t wrap_u8(uint8_t a, uint8_t b) {
  uint8_t x = a;
  x += b;
  x++;
  return x;
}

int16_t inc_i16(int16_t a) {
  int16_t x = a;
  ++x;
  --x;
  return x;
}

uint32_t wrap_u32(uint32_t a, uint32_t b) {
  return (a + b) * 3u - 1u;
}

int64_t add_i64(int64_t a, int64_t b) {
  return a + b;
}

uint64_t wrap_u64(uint64_t a, uint64_t b) {
  return (a - b) ^ (a << 3);
}

size_t use_size(size_t n, ptrdiff_t d) {
  return n + static_cast<size_t>(d);
}

// lhl-case: add_i8 [100,50]
// lhl-case: add_i8 [-128,-1]
// lhl-case: wrap_u8 [250,10]
// lhl-case: wrap_u8 [255,0]
// lhl-case: inc_i16 [32767]
// lhl-case: inc_i16 [-32768]
// lhl-case: wrap_u32 [4294967295,1]
// lhl-case: wrap_u32 [100,200]
// lhl-case: add_i64 [9223372036854775806,1]
// lhl-case: add_i64 [9223372036854775807,1]
// lhl-case: wrap_u64 [0,1]
// lhl-case: wrap_u64 [18446744073709551615,1]
// lhl-case: use_size [10,-3]
// lhl-case: use_size [0,-1]
