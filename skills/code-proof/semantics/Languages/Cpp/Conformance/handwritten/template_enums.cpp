// Non-type template parameters of enum type: unscoped without a fixed
// underlying type (unsigned int), scoped with a signed char-sized one (clang
// gives its argument as a character literal of the value's unsigned bits),
// one with an unsigned 64-bit type at its maximum, and one in a namespace.
// Each enumerator is its own specialization, keyed with the enum's value
// (cases call them through plain wrappers: a case names a function by `[\w.]+`).
#include <cstdint>

enum Color { Red, Green, Blue = 7 };
enum class Tiny : int8_t { Min = -128, Mid = -1, Max = 127 };
enum class Wide : uint64_t { Zero = 0, Top = 18446744073709551615u };

namespace geo {
enum class Axis { X = -5, Y = 9 };
}

template <Color C>
int32_t scale(int32_t x) { return x * 10 + C; }

template <Tiny T>
int32_t shift(int32_t x) { return x - static_cast<int32_t>(T); }

template <Wide W>
uint64_t add_wide(uint64_t x) { return x + static_cast<uint64_t>(W); }

template <geo::Axis A, bool Flip>
int32_t axis(int32_t x) {
  int32_t a = static_cast<int32_t>(A);
  return Flip ? x - a : x + a;
}

int32_t colors(int32_t x) {
  int32_t r = scale<Red>(x);
  int32_t g = scale<Green>(x);
  int32_t b = scale<Blue>(x);
  return r * 9 + g * 3 + b;
}

int32_t tinies(int32_t x) {
  int32_t a = shift<Tiny::Min>(x);
  int32_t b = shift<Tiny::Mid>(x);
  int32_t c = shift<Tiny::Max>(x);
  return a * 7 + b * 5 + c;
}

uint64_t wides(uint64_t x) {
  uint64_t a = add_wide<Wide::Top>(x);
  uint64_t b = add_wide<Wide::Zero>(x);
  return a ^ b;
}

int32_t axes(int32_t x) {
  int32_t a = axis<geo::Axis::X, false>(x);
  int32_t b = axis<geo::Axis::Y, true>(x);
  return a * 4 + b;
}

// lhl-case: colors [2]
// lhl-case: colors [-100]
// lhl-case: tinies [1]
// lhl-case: tinies [-50]
// lhl-case: wides [0]
// lhl-case: wides [12345]
// lhl-case: axes [3]
// lhl-case: axes [-7]
