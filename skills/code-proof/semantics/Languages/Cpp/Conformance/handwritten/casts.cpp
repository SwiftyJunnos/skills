// static_cast and C-style casts between signed/unsigned integer types and bool
// (C++20 [conv.integral]: modulo 2^N).
#include <cstdint>

uint32_t neg_to_u32(int32_t x) {
  return static_cast<uint32_t>(x);
}

int32_t u32_to_i32(uint32_t x) {
  return static_cast<int32_t>(x);
}

int8_t narrow_i8(int32_t x) {
  return (int8_t)x;
}

uint16_t narrow_u16(int64_t x) {
  return static_cast<uint16_t>(x);
}

int64_t widen_chain(int8_t x) {
  uint8_t u = static_cast<uint8_t>(x);
  return static_cast<int64_t>(u);
}

// lhl-case: neg_to_u32 [-1]
// lhl-case: neg_to_u32 [-2147483648]
// lhl-case: u32_to_i32 [4294967295]
// lhl-case: u32_to_i32 [2147483648]
// lhl-case: narrow_i8 [255]
// lhl-case: narrow_i8 [128]
// lhl-case: narrow_i8 [-129]
// lhl-case: narrow_u16 [-1]
// lhl-case: narrow_u16 [65537]
// lhl-case: widen_chain [-1]
// lhl-case: widen_chain [127]
