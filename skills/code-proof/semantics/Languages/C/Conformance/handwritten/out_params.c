// Pointer parameters used only as out-parameters (copy-in/copy-out): `T *p`
// read and written as `*p` and `p->f`, `const T *p` read-only (by value);
// call sites pass `&x` of a local or parameter, `&s.f` of a field, or a
// pointer parameter on. A call with out-parameters runs before the rest of
// its statement; the out-argument's object is named nowhere else in it.
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

struct tmv { int sec; int min; int hour; int yday; int year; };
struct dmy { int d; int m; int y; };
struct acc { int64_t sum; uint8_t n; bool any; int hist[4]; };

// Years since 1970 in seconds, and whether `year` is a leap year.
long long year_to_secs(long long year, int *is_leap) {
  *is_leap = year % 4 == 0 && (year % 100 != 0 || year % 400 == 0);
  long long days = (year - 1970) * 365;
  return days * 86400;
}

int secs_to_tm(long long t, struct tmv *tm) {
  if (t < 0) return -1;
  tm->sec = (int)(t % 60);
  tm->min = (int)(t / 60 % 60);
  tm->hour = (int)(t / 3600 % 24);
  long long days = t / 86400;
  int y = 1970;
  int leap = 0;
  while (days >= 365) {
    long long base = year_to_secs(y, &leap);
    days -= 365 + leap;
    y++;
    if (base < 0) abort();
  }
  tm->yday = (int)days;
  tm->year = y;
  return 0;
}

void update_dmy(struct dmy *d) {
  d->d += 1;
  if (d->d > 28 + (d->m == 2 ? 0 : 2)) {
    d->d = 1;
    (*d).m++;
  }
  if (d->m > 12) {
    d->m = 1;
    d->y = d->y + 1;
  }
}

int tm_hours(const struct tmv *tm) { return tm->hour + 24 * tm->yday; }

// Reads the initial value (copy-in), writes twice, returns nothing.
void twice(int *p) {
  *p = *p * 2;
  (*p) += 1;
}

// Passes its own out-parameter on, and a field of it.
void twice_both(struct dmy *d) {
  twice(&d->d);
  twice(&(*d).m);
  update_dmy(d);
}

void add(struct acc *a, const int *v) {
  a->sum += *v;
  a->n++;
  a->any = true;
  a->hist[*v & 3] += 1;
}

// An index outside a member array, through the pointer: undefined.
void hist_at(struct acc *a, int i, const struct acc *b, int j) { a->hist[i] = b->hist[j]; }

void reset(struct acc *a, const struct acc *from) { *a = *from; }

uint8_t wrap8(uint8_t *u, int k) {
  *u += (uint8_t)k;
  return *u;
}

void set_flag(bool *b, int v) { *b = v; }

// Writes, then overflows: the outcome is undefined, whatever was written.
int overflow_after(int *p, int x) {
  *p = 5;
  return x + 1;
}

void abort_after(int *p) {
  *p = 7;
  abort();
}

typedef struct dmy date;
typedef int64_t secs_t;

void swap(int *p, int *q) {
  int t = *p;
  *p = *q;
  *q = t;
}

// Two distinct out-parameters passed on.
void swap_on(int *p, int *q) { swap(q, p); }

void split(secs_t t, date *d, secs_t *rest) {
  d->d = (int)(t / 86400 % 28) + 1;
  d->m = 1;
  d->y = 1970;
  *rest = t % 86400;
}

// --- callers (the cases) ---

int leap(long long year) {
  int l = 9;
  long long s = year_to_secs(year, &l);
  return l * 1000000 + (int)(s / 86400 % 1000000);
}

int hours(long long t) {
  struct tmv tm = {0, 0, 0, 0, 0};
  int r = secs_to_tm(t, &tm);
  if (r != 0) return r;
  return tm_hours(&tm);
}

struct tmv to_tm(long long t) {
  struct tmv tm = {1, 2, 3, 4, 5};
  if (secs_to_tm(t, &tm) < 0) tm.sec = -100;
  return tm;
}

struct dmy days_after(int d, int m, int y, int n) {
  struct dmy x = {d, m, y};
  for (int i = 0; i < n; update_dmy(&x)) i++;
  return x;
}

int twice_n(int a, int n) {
  for (int i = 0; i < n; i++) twice(&a);
  return a;
}

struct dmy both(int d, int m, int y) {
  struct dmy x = {d, m, y};
  twice_both(&x);
  return x;
}

struct acc accumulate(int a, int b, int c) {
  struct acc s = {0, 0, false, {0}};
  add(&s, &a);
  add(&s, &b);
  int k = c;
  add(&s, &k);
  return s;
}

struct acc copy_acc(int a) {
  struct acc s = {0, 250, false, {0}};
  struct acc t = {a, 1, true, {a, 0, 0, a}};
  reset(&s, &t);
  return s;
}

int wraps(int a, int k) {
  uint8_t u = (uint8_t)a;
  uint8_t r = wrap8(&u, k);
  return r * 1000 + u;
}

int field_out(int a) {
  struct dmy x = {a, a, a};
  twice(&x.m);
  int y = a;
  twice(&y);
  return x.d * 10000 + x.m * 100 + y;
}

int flag(int v) {
  bool b = false;
  set_flag(&b, v);
  return b;
}

int inc_ret_plain(int x) { return x + 1; }

int inc_ret(int *p) {
  *p += 1;
  return *p * 10;
}

// Calls with out-parameters in an if condition, a return, an initializer,
// an assignment, beside other operands and with a value argument.
int forms(int a, int b) {
  int c = a;
  int d = b;
  if (inc_ret(&c) > 30) return inc_ret(&d) + c;
  int e = inc_ret(&c) + d;
  e = inc_ret_plain(e);
  e += inc_ret(&d);
  return e * 1000 + c * 10 + d;
}

int ub_after(int a) {
  int p = 0;
  int r = overflow_after(&p, a);
  return r + p;
}

int abort_case(int a) {
  int p = a;
  abort_after(&p);
  return p;
}

int swaps(int a, int b) {
  swap(&a, &b);
  int x = a * 100 + b;
  swap_on(&a, &b);
  return x * 10000 + a * 100 + b;
}

int param_struct(struct dmy v) {
  update_dmy(&v);
  return v.d * 100 + v.m;
}

int64_t split_case(int64_t t) {
  date d = {0, 0, 0};
  secs_t r = -1;
  split(t, &d, &r);
  return r * 100 + d.d;
}

int hist_case(int i, int j) {
  struct acc a = {0, 0, false, {1, 2, 3, 4}};
  struct acc b = {0, 0, false, {5, 6, 7, 8}};
  hist_at(&a, i, &b, j);
  return a.hist[0] * 1000 + a.hist[1] * 100 + a.hist[2] * 10 + a.hist[3];
}

// lhl-case: hist_case [0,3]
// lhl-case: hist_case [3,0]
// lhl-case: hist_case [4,0]
// lhl-case: hist_case [0,4]
// lhl-case: hist_case [-1,0]
// lhl-case: swaps [1,2]
// lhl-case: swaps [7,7]
// lhl-case: param_struct [[30,12,1]]
// lhl-case: param_struct [[28,2,1]]
// lhl-case: split_case [86401]
// lhl-case: split_case [-86401]
// lhl-case: leap [2000]
// lhl-case: leap [1900]
// lhl-case: leap [2024]
// lhl-case: leap [2023]
// lhl-case: leap [-4]
// lhl-case: leap [9223372036854775807]
// lhl-case: hours [100000]
// lhl-case: hours [-5]
// lhl-case: hours [0]
// lhl-case: to_tm [86399]
// lhl-case: to_tm [951782400]
// lhl-case: to_tm [-1]
// lhl-case: days_after [30,12,1999,1]
// lhl-case: days_after [28,2,2000,1]
// lhl-case: days_after [1,1,2000,400]
// lhl-case: days_after [5,5,5,0]
// lhl-case: twice_n [0,3]
// lhl-case: twice_n [1,30]
// lhl-case: twice_n [1,31]
// lhl-case: both [3,4,2020]
// lhl-case: both [14,6,2020]
// lhl-case: accumulate [1,2,3]
// lhl-case: accumulate [-5,6,7]
// lhl-case: accumulate [2147483647,2147483647,2147483647]
// lhl-case: copy_acc [9]
// lhl-case: wraps [250,10]
// lhl-case: wraps [0,-1]
// lhl-case: field_out [3]
// lhl-case: flag [0]
// lhl-case: flag [-7]
// lhl-case: forms [1,1]
// lhl-case: forms [3,5]
// lhl-case: forms [2,8]
// lhl-case: forms [0,214748364]
// lhl-case: forms [5,2147483647]
// lhl-case: ub_after [1]
// lhl-case: ub_after [2147483647]
// lhl-case: abort_case [1]
