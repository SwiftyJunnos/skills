// Lvalue reference parameters (T& and const T&): copy-in/copy-out, struct
// fields, array elements, chained ref calls, early return, abort.
#include <cstdint>
#include <cstdlib>

struct Pair {
  int32_t a;
  int32_t b;
};

void swap_i32(int32_t& x, int32_t& y) {
  int32_t t = x;
  x = y;
  y = t;
}

int32_t add_and_bump(int32_t& acc, const int32_t& delta) {
  if (delta < 0) return -1;
  acc += delta;
  return acc;
}

void inc_twice(int32_t& x) {
  x += 1;
  int32_t& r = x;
  r += 1;
}

void fail_if_zero(int32_t& x) {
  if (x == 0) std::abort();
  x = 99;
}

Pair test_swap(int32_t a, int32_t b) {
  swap_i32(a, b);
  Pair p{a, b};
  return p;
}

Pair test_add_and_bump(int32_t start, int32_t d) {
  int32_t acc = start;
  int32_t r = add_and_bump(acc, d);
  Pair out{acc, r};
  return out;
}

int32_t test_elem_ref(int32_t i) {
  int32_t a[3] = {10, 20, 30};
  inc_twice(a[i]);
  return a[0] + a[1] + a[2];
}

int32_t test_abort_ref(int32_t x) {
  fail_if_zero(x);
  return x;
}

// lhl-case: test_swap [1,2]
// lhl-case: test_swap [-5,9]
// lhl-case: test_add_and_bump [10,5]
// lhl-case: test_add_and_bump [10,-1]
// lhl-case: test_elem_ref [0]
// lhl-case: test_elem_ref [2]
// lhl-case: test_elem_ref [3]
// lhl-case: test_abort_ref [1]
// lhl-case: test_abort_ref [0]
