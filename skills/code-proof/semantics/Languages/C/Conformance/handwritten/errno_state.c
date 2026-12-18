// errno (C17 7.5) read and set by the program: glibc defines it as
// `(*__errno_location ())`; the model is a mutable int threaded through
// the calls, zero at program startup (7.5p3). A conversion routine sets
// it to EOVERFLOW on overflow and leaves it alone otherwise; a caller
// saves and restores it around a call, or reads it to tell success from
// failure.
#include <errno.h>
#include <stdint.h>
#include <stdlib.h>

// Days to seconds, with errno set on overflow (the value is unchanged on
// success, as C library functions behave).
static int64_t days_to_secs(int64_t days) {
  if (days > 106751991167300 || days < -106751991167300) {
    errno = EOVERFLOW;
    return -1;
  }
  return days * 86400;
}

// errno cleared, the call made, errno read back.
int64_t convert(int64_t days) {
  errno = 0;
  int64_t s = days_to_secs(days);
  if (errno != 0) return -1000 - errno;
  return s;
}

// errno at entry (0 at startup) read without being set.
int32_t initial(int32_t x) {
  return errno + x;
}

// Saved and restored around a failing call; the failure seen in between.
static int32_t try_twice(int64_t a, int64_t b) {
  int32_t saved = errno;
  int32_t fails = 0;
  days_to_secs(a);
  if (errno == EOVERFLOW) fails++;
  errno = 0;
  days_to_secs(b);
  if (errno == EOVERFLOW) fails += 10;
  errno = saved;
  return fails;
}

int32_t fails_of(int64_t a, int64_t b) {
  errno = ERANGE;
  int32_t f = try_twice(a, b);
  return f * 1000 + errno;
}

// Set in a callee, observed by the caller's caller; compound assignment
// and increment of errno; abort after setting it.
static void bump(int32_t k) {
  errno += k;
  errno++;
}

static int32_t chain(int32_t k) {
  bump(k);
  if (errno > 100) abort();
  return errno;
}

int32_t chained(int32_t k) {
  errno = 1;
  int32_t r = chain(k);
  return r * 1000 + errno;
}

// Overflow of errno itself is signed overflow: ub.
int32_t overflow(int32_t k) {
  errno = 2147483647;
  bump(k);
  return errno;
}

// lhl-case: convert [1]
// lhl-case: convert [-1]
// lhl-case: convert [106751991167300]
// lhl-case: convert [106751991167301]
// lhl-case: convert [-106751991167301]
// lhl-case: initial [5]
// lhl-case: initial [-5]
// lhl-case: fails_of [1,1]
// lhl-case: fails_of [106751991167301,1]
// lhl-case: fails_of [1,-106751991167301]
// lhl-case: fails_of [106751991167301,106751991167301]
// lhl-case: chained [0]
// lhl-case: chained [7]
// lhl-case: chained [99]
// lhl-case: chained [98]
// lhl-case: overflow [0]
// lhl-case: overflow [-1]
