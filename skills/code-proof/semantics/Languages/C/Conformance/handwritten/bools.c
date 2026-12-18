// C's int/Boolean model: comparisons, !, && and || yield int 0 or 1; an int
// condition is "not zero"; a store into _Bool converts (any non-zero is 1);
// casts to int and _Bool; && and || short-circuit (the right operand would be
// undefined or abort).
#include <stdbool.h>
#include <stdlib.h>
#include <limits.h>

int cmp_sum(int a, int b) {
  return (a < b) + (a <= b) + (a > b) + (a >= b) + (a == b) * 10 + (a != b) * 100;
}

int lnot(int a) { return !a + !!a * 2; }

int logic(int a, int b) { return (a && b) * 4 + (a || b) * 2 + (!a || b); }

bool to_bool(int a) { return a; }

int bool_arith(bool p, bool q) { return p + q + (p - q) * 3; }

int casts(int a) { return (int)(bool)a + (int)(a > 3) + (bool)(a - 1); }

int cond_int(int a) {
  int r = 0;
  if (a) r += 1;
  while (a) { r += 10; a = 0; }
  return a ? 100 : r;
}

int short_circuit(int a) {
  return a != 0 && INT_MAX / a > 1;
}

int short_or(int a) {
  return a == 0 || 10 / a == 2;
}

int guard_abort(int a) {
  if (a < 0 || a > 100) abort();
  return a;
}

bool flip(bool b) {
  bool c = !b;
  c = c && true;
  return c == false ? false : true;
}

int ternary_nest(int a) { return a < 0 ? -1 : a == 0 ? 0 : (a > 100 ? 2 : 1); }

bool both(bool a, bool b) { return a == b; }

// lhl-case: cmp_sum [1,2]
// lhl-case: cmp_sum [2,2]
// lhl-case: cmp_sum [-2147483648,2147483647]
// lhl-case: lnot [0]
// lhl-case: lnot [-7]
// lhl-case: logic [0,5]
// lhl-case: logic [3,5]
// lhl-case: logic [0,0]
// lhl-case: to_bool [0]
// lhl-case: to_bool [-2147483648]
// lhl-case: to_bool [256]
// lhl-case: bool_arith [true,false]
// lhl-case: bool_arith [false,true]
// lhl-case: bool_arith [true,true]
// lhl-case: casts [0]
// lhl-case: casts [1]
// lhl-case: casts [5]
// lhl-case: casts [-2147483648]
// lhl-case: cond_int [0]
// lhl-case: cond_int [9]
// lhl-case: short_circuit [0]
// lhl-case: short_circuit [1]
// lhl-case: short_circuit [-1]
// lhl-case: short_or [0]
// lhl-case: short_or [5]
// lhl-case: guard_abort [50]
// lhl-case: guard_abort [101]
// lhl-case: guard_abort [-1]
// lhl-case: flip [true]
// lhl-case: flip [false]
// lhl-case: ternary_nest [-9]
// lhl-case: ternary_nest [0]
// lhl-case: ternary_nest [7]
// lhl-case: ternary_nest [1000]
// lhl-case: both [true,true]
// lhl-case: both [true,false]
