// A _Bool as an array index: `a[b]` is `*(a + b)` and the `+` promotes the
// _Bool to int (0 or 1), for a read, an assigned element, a compound
// assignment and an increment, and for an element of a _Bool array used as an
// index. Each function reads its index from an int argument through _Bool, so
// every case exercises both index values.
#include <stdbool.h>

int read_index(int k) {
  int a[2] = {10, 20};
  bool b = k > 0;
  return a[b];
}

int store_index(int k) {
  int a[2] = {0, 0};
  bool b = k;
  a[b] = 7;
  return a[0] * 10 + a[1];
}

int compound_index(int k) {
  int a[2] = {1, 2};
  bool b = k != 0;
  a[b] += 5;
  a[b]++;
  return a[0] * 100 + a[1];
}

int bool_array_index(int k) {
  bool bs[2] = {false, k > 3};
  int a[2] = {30, 40};
  return a[bs[1]] + a[bs[0]];
}

int not_index(int k) {
  int a[2] = {5, 6};
  bool b = k;
  return a[b] * 10 + a[!b];
}

// lhl-case: read_index [0]
// lhl-case: read_index [5]
// lhl-case: read_index [-3]
// lhl-case: store_index [0]
// lhl-case: store_index [9]
// lhl-case: compound_index [0]
// lhl-case: compound_index [-1]
// lhl-case: bool_array_index [2]
// lhl-case: bool_array_index [4]
// lhl-case: not_index [0]
// lhl-case: not_index [1]
