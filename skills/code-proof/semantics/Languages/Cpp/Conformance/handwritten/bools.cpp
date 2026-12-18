// Native C++ bool: literals, logical operators, short-circuiting, comparisons.
#include <cstdint>

bool logic(bool a, bool b) {
  return (a && !b) || (!a && b);
}

bool safe_div_gt(int32_t a, int32_t b, int32_t k) {
  return b != 0 && (a / b) > k;
}

bool safe_or(int32_t a, int32_t b) {
  return b == 0 || (a / b) == 2;
}

int32_t bool_to_int(bool a, bool b) {
  int32_t x = static_cast<int32_t>(a);
  int32_t y = static_cast<int32_t>(b);
  return x * 10 + y;
}

bool int_to_bool(int32_t x) {
  return static_cast<bool>(x);
}

bool cmp_bool(bool a, bool b) {
  return a < b;
}

// lhl-case: logic [true,false]
// lhl-case: logic [true,true]
// lhl-case: logic [false,false]
// lhl-case: safe_div_gt [10,2,4]
// lhl-case: safe_div_gt [10,0,4]
// lhl-case: safe_or [10,0]
// lhl-case: safe_or [10,5]
// lhl-case: safe_or [10,3]
// lhl-case: bool_to_int [true,false]
// lhl-case: bool_to_int [false,true]
// lhl-case: int_to_bool [0]
// lhl-case: int_to_bool [-42]
// lhl-case: cmp_bool [false,true]
// lhl-case: cmp_bool [true,false]
