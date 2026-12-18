// Evaluation order: what the slice admits. A call may sit next to operands
// that cannot fail (variables, literals, comparisons, & | ^ ~); && || ?: and
// statements sequence their operands, so a call that aborts can follow or
// precede a failing operation there; a call's arguments are evaluated before
// the call (a failing argument wins over an abort inside the callee).
#include <stdlib.h>

int check(int v) {
  if (v < 0) abort();
  return v;
}

int beside_pure(int a, int b) {
  return check(a) - (b & 7) + (a == b) + (b < 0 ? ~b : b | 1);
}

int sequenced_and(int a) {
  return a > 0 && check(a - 1) >= 0 && 100 / a > 1;
}

int sequenced_cond(int a) {
  return a ? 10 / a : check(a - 1);
}

int args_first(int a) {
  return check(a + 1);
}

int statements(int a) {
  int x = 2147483647 - a;
  int y = check(x - 5);
  int z = x + 1;
  return y + z;
}

int index_then_call(int i) {
  int v[3] = {1, 2, 3};
  int e = v[i];
  return check(e - 2);
}

int const_index(int a) {
  int v[3] = {5, 6, 7};
  v[2] = check(a);
  return v[0] * check(a) + v[2];
}

int store_call(int i) {
  int v[3] = {0};
  int r = check(i);
  v[i] = r;
  return v[0] + v[1] + v[2];
}

// lhl-case: beside_pure [3,4]
// lhl-case: beside_pure [-1,4]
// lhl-case: beside_pure [2147483647,-2147483648]
// lhl-case: beside_pure [2147483647,-1]
// lhl-case: sequenced_and [0]
// lhl-case: sequenced_and [1]
// lhl-case: sequenced_and [50]
// lhl-case: sequenced_cond [0]
// lhl-case: sequenced_cond [5]
// lhl-case: args_first [2147483647]
// lhl-case: args_first [-2]
// lhl-case: args_first [-1]
// lhl-case: statements [0]
// lhl-case: statements [2147483647]
// lhl-case: statements [-1]
// lhl-case: index_then_call [2]
// lhl-case: index_then_call [0]
// lhl-case: index_then_call [3]
// lhl-case: const_index [4]
// lhl-case: const_index [-4]
// lhl-case: const_index [2147483647]
// lhl-case: store_call [2]
// lhl-case: store_call [3]
// lhl-case: store_call [-1]
