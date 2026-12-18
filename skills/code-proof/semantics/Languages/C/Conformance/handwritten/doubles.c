// `double` (IEEE binary64): literals, integer <-> double conversions (double to int truncates;
// out of range is undefined), + - * /, the comparisons, ?: at double, fabs, floor, a double
// local and a double out-parameter. The case interface stays integer.
#include <math.h>
#include <limits.h>
#include <stdint.h>

static void decimal_hour(int hour, int min, int sec, int us, double *h)
{
  if (hour >= 0) {
    *h = ((double)hour + (double)min / 60 + (double)sec / 3600) + (double)us / 3600000000LL;
  } else {
    *h = ((double)hour - (double)min / 60 - (double)sec / 3600) - (double)us / 3600000000LL;
  }
}

// 1 when (h1:m1) is earlier than (h2:m2) as decimal hours.
int earlier(int h1, int m1, int h2, int m2)
{
  double a, b;
  decimal_hour(h1, m1, 0, 0, &a);
  decimal_hour(h2, m2, 0, 0, &b);
  return a < b;
}

// timelib_diff_days' other branch: |floor(x - y) / 86400| clamped to INT_MAX.
int days(int64_t x, int64_t y)
{
  double ddays = fabs(floor(x - y) / 86400);
  return ddays <= INT_MAX ? ddays : INT_MAX;
}

// truncation toward zero and the comparisons
int trunc_div(int a, int b) { return (int)((double)a / b); }
int cmp(int a, int b) { double x = a, y = b; return (x < y) + 2 * (x <= y) + 4 * (x > y) + 8 * (x >= y) + 16 * (x == y) + 32 * (x != y); }
int floor_div(int a, int b) { return (int)floor((double)a / b); }
int scaled(int a) { return (int)(a * 0.5 + 0.25 - 1e-3); }
// out of range: undefined
int big(int64_t x) { return (int)(double)x; }
int64_t roundtrip(int64_t x) { return (int64_t)(double)x; }
// formerly a rejection program: a double literal converted to int
int lit(int a) { return a + (int)1.5; }

// lhl-case: earlier [1,50,1,10]
// lhl-case: earlier [1,10,1,50]
// lhl-case: earlier [-1,30,-1,0]
// lhl-case: days [0,86400]
// lhl-case: days [86399,0]
// lhl-case: days [-9223372036854775807,9223372036854775807]
// lhl-case: days [9223372036854775807,-9223372036854775807]
// lhl-case: days [1000000000000000,-1000000000000000]
// lhl-case: trunc_div [7,2]
// lhl-case: trunc_div [-7,2]
// lhl-case: trunc_div [1,3]
// lhl-case: cmp [1,2]
// lhl-case: cmp [2,2]
// lhl-case: cmp [3,2]
// lhl-case: floor_div [-7,2]
// lhl-case: floor_div [7,2]
// lhl-case: scaled [5]
// lhl-case: scaled [-5]
// lhl-case: big [2147483647]
// lhl-case: big [2147483648]
// lhl-case: big [-2147483649]
// lhl-case: roundtrip [9007199254740993]
// lhl-case: roundtrip [9223372036854775807]
// lhl-case: roundtrip [-9223372036854775808]
// lhl-case: lit [1]
// lhl-case: lit [-1]
// lhl-case: lit [2147483646]
