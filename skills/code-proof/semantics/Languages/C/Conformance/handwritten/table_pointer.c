// Pointers into static const tables (README, "Pointer walks"): `const int
// *ip = mon_days[leap];` then `ip[k]`, `*ip++`, an end pointer, passed on.
// The row is the array the pointer points into: an access outside the row
// is undefined even when the table holds an element there (C17 J.2, the
// `a[1][7]` example), which no build reports, and one past the table's end
// is reported only by AddressSanitizer as a global-buffer-overflow, which
// the harness does not count as undefined behaviour; both kinds are left
// out of the cases (DIVERGENCES.md 13). A row index outside the table is
// reported by the typed bounds check (`month_day [2023,365]` reads row 0,
// in range). A calendar's month lengths, a whole one-dimensional table,
// `&t[i][k]`, an end pointer, structs.
#include <stdint.h>

static const int32_t mon_days[2][12] = {
  { 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31 },
  { 31, 29, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31 },
};
static const int16_t year_days[2] = { 365, 366 };

static int32_t is_leap(int32_t y) {
  return (y % 4 == 0 && y % 100 != 0) || y % 400 == 0;
}

// Day of the year (0-based) to month and day: a walk of the row.
int32_t month_day(int32_t year, int32_t yday) {
  const int32_t *ip = mon_days[is_leap(year)];
  int32_t m = 0;
  while (yday >= ip[m]) {
    yday -= ip[m];
    m++;
  }
  return (m + 1) * 100 + yday + 1;
}

// Month and day to the day of the year: `*ip++` over the months before.
int32_t day_of_year(int32_t year, int32_t mon, int32_t mday) {
  const int32_t *ip = mon_days[is_leap(year)];
  int32_t d = mday - 1;
  for (int32_t i = 1; i < mon; i++) d += *ip++;
  return d;
}

// Days in a month: the row's element directly; a whole 1-D table.
int32_t month_len(int32_t leap, int32_t mon) {
  const int32_t *ip = mon_days[leap];
  const int16_t *yp = year_days;
  return ip[mon] * 1000 + yp[leap];
}

// A row passed on to a walked in-parameter, from an interior element.
static int32_t sum_n(const int32_t *p, int32_t n) {
  int32_t s = 0;
  for (int32_t i = 0; i < n; i++) s += p[i];
  return s;
}

int32_t days_from(int32_t leap, int32_t from, int32_t n) {
  const int32_t *ip = &mon_days[leap][from];
  return sum_n(ip, n);
}

// An end pointer over a row; the pointer stepped by `ip += k`.
int32_t quarter(int32_t leap, int32_t q) {
  const int32_t *ip = mon_days[leap];
  const int32_t *end = ip + 12;
  int32_t s = 0;
  ip += 3 * q;
  for (int32_t i = 0; i < 3 && ip < end; i++) s += *ip++;
  return s * 100 + (int32_t)(end - ip);
}

// A table of structs; a block-scope table.
struct span { int32_t lo, hi; };
static const struct span spans[2][2] = { { { 0, 9 }, { 10, 99 } }, { { -9, -1 }, { -99, -10 } } };

int32_t span_of(int32_t neg, int32_t k) {
  static const int8_t sign[2] = { 1, -1 };
  const struct span *sp = spans[neg];
  const int8_t *sg = sign;
  return (sp[k].hi - sp->lo) * sg[neg];
}

// lhl-case: month_day [2023,0]
// lhl-case: month_day [2023,58]
// lhl-case: month_day [2024,59]
// lhl-case: month_day [2023,59]
// lhl-case: month_day [2023,364]
// lhl-case: month_day [1900,59]
// lhl-case: month_day [2000,59]
// lhl-case: day_of_year [2024,3,1]
// lhl-case: day_of_year [2023,12,31]
// lhl-case: day_of_year [2024,12,31]
// lhl-case: day_of_year [2024,13,1]
// lhl-case: month_len [0,1]
// lhl-case: month_len [1,1]
// lhl-case: month_len [1,11]
// lhl-case: days_from [0,0,12]
// lhl-case: days_from [1,1,2]
// lhl-case: days_from [1,11,1]
// lhl-case: days_from [1,12,0]
// lhl-case: days_from [1,13,0]
// lhl-case: quarter [0,0]
// lhl-case: quarter [1,0]
// lhl-case: quarter [1,3]
// lhl-case: quarter [1,4]
// lhl-case: span_of [0,1]
// lhl-case: span_of [1,1]
// lhl-case: span_of [1,0]
