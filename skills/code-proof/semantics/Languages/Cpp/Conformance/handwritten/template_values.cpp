// Non-type template arguments read at their parameter's type: a `bool`
// parameter instantiated with `true` and with `false`, and integer parameters
// at the edges of their types (an unsigned maximum, a signed minimum), which
// clang's dump gives as sign-extended bits. Each specialization is a function
// of its own; overflow inside one is that instantiation's arithmetic.
#include <cstdint>

template <bool Neg>
int32_t flip(int32_t x) { return Neg ? -x : x; }

template <bool A, bool B>
int32_t both(int32_t x) { return (A && !B) ? x * 2 : (A || B) ? x + 1 : x; }

template <uint32_t N>
uint32_t add_u32(uint32_t x) { return x + N; }

template <int64_t N>
int64_t add_i64(int64_t x) { return x + N; }

template <uint64_t N>
uint64_t add_u64(uint64_t x) { return x + N; }

int32_t flips(int32_t x) {
  int32_t a = flip<true>(x);
  int32_t b = flip<false>(x);
  return a * 3 + b;
}

int32_t bools(int32_t x) {
  int32_t a = both<true, false>(x);
  int32_t b = both<false, true>(x);
  int32_t c = both<false, false>(x);
  int32_t d = both<true, true>(x);
  return a * 1000 + b * 100 + c * 10 + d;
}

uint32_t u32_edges(uint32_t x) {
  uint32_t a = add_u32<4294967295u>(x);
  uint32_t b = add_u32<1>(x);
  return a ^ b;
}

int64_t i64_min(int64_t x) { return add_i64<(-9223372036854775807 - 1)>(x); }

uint64_t u64_max(uint64_t x) { return add_u64<18446744073709551615u>(x); }

// lhl-case: flips [5]
// lhl-case: flips [-2147483648]
// lhl-case: bools [7]
// lhl-case: bools [-3]
// lhl-case: u32_edges [0]
// lhl-case: u32_edges [4294967295]
// lhl-case: i64_min [9223372036854775807]
// lhl-case: i64_min [-1]
// lhl-case: u64_max [1]
// lhl-case: u64_max [0]
