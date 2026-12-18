// A `const T *` parameter cast to `T *` and written through: a lazily
// computed cache field filled in by a getter that takes its object as const
// (C17 6.7.3p6: the write is defined because the caller's object is not
// const). The parameter is an out-parameter for that call (copy-in/copy-out):
// the cast as a local alias `T *d = (T *)cd;`, as the base of `->` and of `*`,
// reads through the const pointer after the write, passing the const pointer
// on (to another such function, or `&cd->m` to an integer one), and calls in
// initializers, conditions and returns.
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

struct date {
  int32_t julian;     // 0: not computed yet
  int32_t day, month, year;
  bool julian_ok;
};

static const int16_t cum_days[13] = {0, 0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334};

static bool is_leap(int32_t y) { return (y % 4 == 0 && y % 100 != 0) || y % 400 == 0; }

// Fills in the cache; returns whether it had to compute it.
static bool update_julian(const struct date *cd) {
  struct date *d = (struct date *)cd;
  if (d->julian_ok) return false;
  int32_t y = cd->year - 1;
  int32_t j = y * 365 + y / 4 - y / 100 + y / 400 + cum_days[cd->month] + cd->day;
  if (cd->month > 2 && is_leap(cd->year)) j++;
  d->julian = j;
  d->julian_ok = true;
  return true;
}

static int32_t get_julian(const struct date *cd) {
  update_julian(cd);
  return cd->julian;
}

static int32_t weekday(const struct date *d) {
  return (get_julian(d) - 1) % 7 + 1;
}

static void touch_int(const int32_t *cp) { *(int32_t *)cp += 1; }

static void touch_field(const struct date *cd) {
  ((struct date *)cd)->day = 1;
  touch_int(&cd->year);
}

// Writes, then fails: abort and undefined behaviour after a write.
static void checked_set(const struct date *cd, int32_t v) {
  struct date *d = (struct date *)cd;
  d->julian = v;
  if (v < 0) abort();
  d->julian = v * 2;
}

int32_t julian(int32_t day, int32_t month, int32_t year) {
  if (month < 1 || month > 12) return -1;
  struct date d = {0, day, month, year, false};
  int32_t j = get_julian(&d);
  int32_t again = get_julian(&d);
  return j + d.julian - again;
}

int32_t computed_twice(int32_t day) {
  struct date d = {0, day, 3, 2024, false};
  bool first = update_julian(&d);
  bool second = update_julian(&d);
  return (first ? 10 : 0) + (second ? 1 : 0);
}

int32_t cached_wins(int32_t stale) {
  struct date d = {stale, 1, 1, 2000, true};
  return get_julian(&d);
}

int32_t day_of_week(int32_t day, int32_t month, int32_t year) {
  struct date d = {0, day, month, year, false};
  if (weekday(&d) == 7) return 70 + d.julian_ok;
  return weekday(&d);
}

struct date touched(int32_t year) {
  struct date d = {5, 20, 6, year, true};
  touch_field(&d);
  return d;
}

int32_t touched_scalar(int32_t x) {
  int32_t v = x;
  touch_int(&v);
  touch_int(&v);
  return v;
}

int32_t set_or_fail(int32_t v) {
  struct date d = {0, 1, 1, 2000, false};
  checked_set(&d, v);
  return d.julian;
}

// lhl-case: julian [1,1,1]
// lhl-case: julian [1,1,2000]
// lhl-case: julian [1,3,2000]
// lhl-case: julian [1,3,1900]
// lhl-case: julian [31,12,2023]
// lhl-case: julian [1,13,2023]
// lhl-case: julian [1,1,2147483647]
// lhl-case: computed_twice [1]
// lhl-case: cached_wins [-5]
// lhl-case: cached_wins [42]
// lhl-case: day_of_week [1,1,2024]
// lhl-case: day_of_week [7,1,2024]
// lhl-case: day_of_week [15,10,1582]
// lhl-case: touched [1999]
// lhl-case: touched [2147483647]
// lhl-case: touched_scalar [0]
// lhl-case: touched_scalar [2147483646]
// lhl-case: set_or_fail [21]
// lhl-case: set_or_fail [-1]
// lhl-case: set_or_fail [1073741824]
