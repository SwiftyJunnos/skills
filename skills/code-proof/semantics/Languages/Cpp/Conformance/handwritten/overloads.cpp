// Function overloading resolved by clang++ (arity, integer width, struct type,
// namespaces, forward declarations).
#include <cstdint>

int32_t combine(int32_t a, int32_t b);
int32_t combine(int32_t a, int32_t b, int32_t c);

int32_t combine(int32_t a, int32_t b) { return a + b; }
int32_t combine(int32_t a, int32_t b, int32_t c) { return a + b + c; }
int64_t combine(int64_t a, int64_t b) { return a * b; }

namespace ns {
int32_t tag(int32_t x) { return x + 100; }
int32_t tag(bool b) { return b ? 200 : 300; }
void step(int32_t& x) { x += 10; }
void step(int32_t& x, int32_t d) { x += d; }
}

int32_t test_overloads(int32_t a, int32_t b, bool flag) {
  int32_t r1 = combine(a, b);
  int32_t r2 = combine(a, b, 1);
  int64_t r3 = combine(static_cast<int64_t>(a), static_cast<int64_t>(b));
  int32_t t = flag ? ns::tag(a) : ns::tag(flag);
  int32_t acc = 0;
  ns::step(acc);
  ns::step(acc, r1);
  return r2 + static_cast<int32_t>(r3) + t + acc;
}

// lhl-case: test_overloads [2,3,true]
// lhl-case: test_overloads [2,3,false]
// lhl-case: test_overloads [-4,5,true]
