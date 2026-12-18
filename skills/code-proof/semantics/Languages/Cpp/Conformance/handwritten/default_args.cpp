// Default arguments ([dcl.fct.default]): clang materialises the initializer at
// each call that omits the argument (CXXDefaultArgExpr), where it is evaluated,
// each time: conversions to the parameter type, constants, enumerators, struct
// values, calls (only when the argument is omitted), defaults added by a later
// declaration, namespaced functions, overloads, non-const reference parameters
// beside defaulted ones.
#include <cstdint>
#include <cstdlib>

constexpr int32_t kStep = 10;
enum class Unit : uint8_t { Byte = 1, Kilo = 10 };
struct Span {
  int32_t lo;
  int32_t hi;
};

int32_t add(int32_t a, int32_t b = 1, int32_t c = kStep * 2) { return a * 10000 + b * 100 + c; }

int64_t widen(int32_t a, int64_t b = 4000000000) { return a + b; }

uint8_t narrow(uint8_t a, uint8_t b = 300 - 50) { return static_cast<uint8_t>(a + b); }

int32_t scale(int32_t v, Unit u = Unit::Kilo) { return v * static_cast<int32_t>(u); }

int32_t width(Span s = {3, 8}) { return s.hi - s.lo; }

bool flag(bool f = true) { return !f; }

char mark(char c = 'x') { return c; }

int32_t fail() {
  abort();
  return 0;
}

int32_t lazy(int32_t a, int32_t b = fail()) { return a + b; }

int32_t risky(int32_t a, int32_t b = 2147483647) { return a + b; }

int32_t later(int32_t a, int32_t b);
int32_t later(int32_t a, int32_t b = 5);
int32_t later(int32_t a, int32_t b) { return a - b; }

namespace geom {
int32_t w0() { return 7; }
int32_t area(int32_t w, int32_t h = w0());
}

int32_t geom::area(int32_t w, int32_t h) { return w * h; }

int32_t pick(int32_t a) { return a; }
int32_t pick(int32_t a, int32_t b, int32_t c = 3) { return a + b + c; }

void accumulate(int32_t& acc, int32_t d = 1) { acc += d; }

int32_t calls(int32_t x) {
  int32_t r1 = add(x);
  int32_t r2 = add(x, 2);
  int32_t r3 = add(x, 2, 3);
  return r1 - r2 + r3;
}

int64_t widen_call(int32_t x) { return widen(x); }

int32_t narrow_call(uint8_t x) { return narrow(x); }

int32_t scale_call(int32_t v, bool explicit_unit) {
  return explicit_unit ? scale(v, Unit::Byte) : scale(v);
}

int32_t width_call(bool given) {
  Span s{1, 100};
  return given ? width(s) : width();
}

int32_t misc_calls() {
  bool f = flag();
  char c = mark();
  return f * 1000 + c;
}

int32_t lazy_call(int32_t x, bool given) {
  return given ? lazy(x, 1) : lazy(x);
}

int32_t risky_call(int32_t x) { return risky(x); }

int32_t later_call(int32_t x) { return later(x); }

int32_t area_call(int32_t w) { return geom::area(w); }

int32_t pick_call(int32_t a) {
  int32_t p = pick(a);
  int32_t q = pick(a, 1);
  return p * 100 + q;
}

int32_t accumulate_call(int32_t n) {
  int32_t acc = 0;
  accumulate(acc);
  accumulate(acc, n);
  accumulate(acc);
  return acc;
}

// lhl-case: calls [1]
// lhl-case: calls [-3]
// lhl-case: widen_call [0]
// lhl-case: widen_call [-2147483648]
// lhl-case: narrow_call [0]
// lhl-case: narrow_call [10]
// lhl-case: scale_call [5,true]
// lhl-case: scale_call [5,false]
// lhl-case: scale_call [300000000,false]
// lhl-case: width_call [true]
// lhl-case: width_call [false]
// lhl-case: misc_calls []
// lhl-case: lazy_call [4,true]
// lhl-case: lazy_call [4,false]
// lhl-case: risky_call [0]
// lhl-case: risky_call [1]
// lhl-case: later_call [8]
// lhl-case: area_call [6]
// lhl-case: pick_call [9]
// lhl-case: accumulate_call [40]
