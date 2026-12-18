// Function templates ([temp.fct]): each specialization clang instantiates is an
// ordinary function keyed by its template arguments. Several types per
// template (narrow, wide, unsigned, bool, enum, struct), non-type parameters,
// explicit and deduced arguments, two parameters, a template calling a template,
// templates in namespaces, default template arguments, templates beside
// overloads, a template whose arguments only appear in the result, and the
// arithmetic rules of each instantiation (signed overflow ub, unsigned wraps).
#include <cstdint>

template <typename T>
T twice(T x) { return x + x; }

template <typename T>
T max_of(T a, T b) { return a < b ? b : a; }

template <typename T, int32_t N>
T add_n(T x) { return static_cast<T>(x + N); }

template <bool Neg>
int32_t sign(int32_t x) { return Neg ? -x : x; }

template <typename To, typename From>
To convert(From f) { return static_cast<To>(f); }

template <typename T = int16_t>
T zero_or(bool b, T v) { return b ? v : static_cast<T>(0); }

template <typename T>
T sum3(T a, T b, T c) {
  T xs[3] = {a, b, c};
  T s = static_cast<T>(0);
  for (T x : xs) s = static_cast<T>(s + x);
  return s;
}

template <typename T>
T twice_twice(T x) { return twice(twice(x)); }

enum class Hue : uint8_t { R = 1, G = 2, B = 4 };

struct P {
  int32_t x;
  int32_t y;
};

template <typename T>
T pick(bool first, T a, T b) { return first ? a : b; }

namespace alg {
template <typename T>
T clamp(T v, T lo, T hi) {
  if (v < lo) return lo;
  if (hi < v) return hi;
  return v;
}
}

int32_t twice(int32_t x, int32_t y) { return x * y; }   // an overload beside the template

int32_t ints(int32_t x) { return twice(x); }

int64_t longs(int64_t x) { return twice(x); }

uint32_t unsigneds(uint32_t x) { return twice(x); }

int32_t narrow(int8_t x) { return twice(x); }          // int8_t + int8_t is int, converted back

int32_t explicit_args(int32_t x) {
  int64_t a = twice<int64_t>(x);
  int32_t b = twice(x, 3);
  return static_cast<int32_t>(a % 1000) + b;
}

int32_t maxes(int32_t a, int32_t b) {
  int32_t m = max_of(a, b);
  uint8_t u = max_of<uint8_t>(static_cast<uint8_t>(a), static_cast<uint8_t>(b));
  bool t = max_of(a > 0, b > 0);
  return m * 1000 + u + t;
}

int32_t non_type(int32_t x) {
  int32_t a = add_n<int32_t, 5>(x);
  int32_t b = add_n<int32_t, -7>(x);
  uint8_t c = add_n<uint8_t, 250>(static_cast<uint8_t>(x));
  return a * 10000 + b * 100 + c;
}

int32_t bool_param(int32_t x) {
  int32_t a = sign<true>(x);
  int32_t b = sign<false>(x);
  return a + b * 2;
}

int64_t conversions(int64_t v) {
  int8_t a = convert<int8_t>(v);
  uint16_t b = convert<uint16_t, int64_t>(v);
  bool c = convert<bool>(v);
  int64_t d = convert<int64_t>(a);
  return d * 1000000 + b * 10 + c;
}

int32_t defaults(bool b) {
  int16_t a = zero_or(b, static_cast<int16_t>(-3));
  int32_t c = zero_or<int32_t>(b, 70000);
  return a + c;
}

int32_t sums(int32_t a) {
  int32_t s = sum3(a, 2, 3);
  uint8_t u = sum3<uint8_t>(200, 50, 10);
  int64_t l = sum3<int64_t>(a, a, a);
  return s + u + static_cast<int32_t>(l % 1000);
}

int32_t nested_templates(int32_t x) { return twice_twice(x); }

int32_t with_enum(bool first) {
  Hue h = pick(first, Hue::R, Hue::B);
  return static_cast<int32_t>(h);
}

int32_t with_struct(bool first) {
  P a{1, 2};
  P b{30, 40};
  P r = pick(first, a, b);
  return r.x + r.y;
}

int32_t clamps(int32_t v) {
  int32_t a = alg::clamp(v, -10, 10);
  int64_t b = alg::clamp<int64_t>(v, 0, 5);
  return a * 100 + static_cast<int32_t>(b);
}

// lhl-case: ints [3]
// lhl-case: ints [1073741824]
// lhl-case: longs [4611686018427387904]
// lhl-case: longs [-5]
// lhl-case: unsigneds [2147483648]
// lhl-case: unsigneds [7]
// lhl-case: narrow [100]
// lhl-case: narrow [-100]
// lhl-case: explicit_args [1500000000]
// lhl-case: maxes [3,-4]
// lhl-case: maxes [-3,4]
// lhl-case: maxes [300,1]
// lhl-case: non_type [10]
// lhl-case: non_type [2147483643]
// lhl-case: bool_param [5]
// lhl-case: bool_param [-2147483648]
// lhl-case: conversions [300]
// lhl-case: conversions [-1]
// lhl-case: conversions [0]
// lhl-case: defaults [true]
// lhl-case: defaults [false]
// lhl-case: sums [1]
// lhl-case: sums [2147483646]
// lhl-case: nested_templates [5]
// lhl-case: nested_templates [536870912]
// lhl-case: with_enum [true]
// lhl-case: with_enum [false]
// lhl-case: with_struct [true]
// lhl-case: with_struct [false]
// lhl-case: clamps [50]
// lhl-case: clamps [-50]
// lhl-case: clamps [3]
