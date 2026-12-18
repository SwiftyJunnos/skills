// lhl-implementation
// A program that is part of a C implementation (a C library, or a library
// written like one) declares identifiers C17 7.1.3 reserves for the
// implementation: a struct tag `_X`, a typedef `__x`, functions `__x`, a
// field `__x`, an enum tag (its constants, objects, parameters and locals keep the rule). The line above says so; then they are the
// program's, except where one would clash with the pinned toolchain
// (reject/reserved_own_*.c).
#include <stdint.h>

struct _Span {
  int32_t __lo;
  int32_t __hi;
  int32_t _Len;
};

typedef struct _Span __span_t;

enum _Unit { UNIT_DAY = 86400, UNIT_HOUR = 3600 };

static int64_t __days_to_secs(int64_t d) {
  return d * UNIT_DAY;
}

int64_t __span_secs(__span_t s) {
  int64_t hours = (int64_t)s._Len * UNIT_HOUR;
  return __days_to_secs((int64_t)s.__hi - s.__lo) + hours;
}

int32_t __span_width(struct _Span s) {
  return s.__hi - s.__lo;
}

// lhl-case: __span_secs [[0,1,2]]
// lhl-case: __span_secs [[-2147483648,2147483647,-2147483648]]
// lhl-case: __span_width [[3,10,0]]
// lhl-case: __span_width [[-2147483648,1,0]]
