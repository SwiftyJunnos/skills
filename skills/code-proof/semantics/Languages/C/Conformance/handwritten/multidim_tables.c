// Multidimensional `static const` arrays (lookup tables), read by a[i][j]
// (C17 6.5.2.1p3: an array of arrays). Each index is bounded by its own
// dimension: a[0][3] of an int[2][3] is undefined, even though the element
// it would denote lies inside the object (C17 J.2, 6.5.6p8); the sanitized
// build checks every subscript. Nested arrays inside structs, and 3-D
// tables too; omitted rows and elements are zero.
#include <stdint.h>
#include <stdbool.h>

static const int32_t days[2][13] = {
  {0, 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31},
  {0, 31, 29, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31},
};

int32_t month_days(bool leap, int32_t m) {
  return days[leap][m];
}

int32_t get(int32_t i, int32_t j) {
  static const int16_t t[3][4] = {{1, 2, 3, 4}, {5, 6}, {-7}};
  return t[i][j];
}

int32_t cube(int32_t i, int32_t j, int32_t k) {
  static const uint8_t c[2][2][3] = {{{1, 2, 3}, {4, 5, 6}}, {{7, 8, 9}}};
  return c[i][j][k];
}

struct row { int32_t v[2]; };
static const struct row rows[2][2] = {{{{1, 2}}, {{3, 4}}}, {{{5, 6}}}};

int32_t row_get(int32_t i, int32_t j, int32_t k) {
  return rows[i][j].v[k];
}

int64_t sizes(void) {
  return (int64_t)sizeof days * 1000000 + (int64_t)sizeof days[0] * 1000 + (int64_t)sizeof rows[1];
}

int32_t sum_row(int32_t i) {
  int32_t s = 0;
  for (int32_t m = 1; m <= 12; m++) {
    s += days[i][m];
  }
  return s;
}

// lhl-case: month_days [false,2]
// lhl-case: month_days [true,2]
// lhl-case: month_days [true,12]
// lhl-case: month_days [true,13]
// lhl-case: month_days [false,13]
// lhl-case: get [0,3]
// lhl-case: get [1,1]
// lhl-case: get [1,3]
// lhl-case: get [2,0]
// lhl-case: get [0,4]
// lhl-case: get [3,0]
// lhl-case: get [-1,3]
// lhl-case: get [1,-1]
// lhl-case: cube [1,1,2]
// lhl-case: cube [1,0,2]
// lhl-case: cube [0,1,3]
// lhl-case: cube [0,2,0]
// lhl-case: cube [2,0,0]
// lhl-case: row_get [1,1,1]
// lhl-case: row_get [0,1,0]
// lhl-case: row_get [0,0,2]
// lhl-case: row_get [0,2,0]
// lhl-case: sizes []
// lhl-case: sum_row [0]
// lhl-case: sum_row [1]
// lhl-case: sum_row [2]
