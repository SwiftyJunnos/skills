// lhl-implementation
// A C library defines the tags its headers declare: `struct tm` is
// <time.h>'s. No header of the oracle's translation unit (the admitted
// ones and the harness's <stdio.h>, <stdlib.h>, <string.h>) names it, so
// the program's own definition cannot clash; a tag those headers name, or
// a function or object named like a library one, stays rejected
// (reject/impl_tag_*.c).
#include <stdint.h>

struct tm {
  int tm_sec;
  int tm_min;
  int tm_hour;
  int tm_mday;
  int tm_mon;
  int tm_year;
  int tm_wday;
  int tm_yday;
  int tm_isdst;
  long tm_gmtoff;
};

static int64_t day_secs(struct tm t) {
  return t.tm_hour * 3600 + t.tm_min * 60 + t.tm_sec;
}

int64_t tm_secs(struct tm t) {
  int64_t s = day_secs(t);
  return s + (int64_t)t.tm_yday * 86400 - t.tm_gmtoff;
}

struct tm tm_norm(struct tm t) {
  t.tm_min += t.tm_sec / 60;
  t.tm_sec %= 60;
  t.tm_hour += t.tm_min / 60;
  t.tm_min %= 60;
  return t;
}

// lhl-case: tm_secs [[1,2,3,4,5,6,0,10,0,3600]]
// lhl-case: tm_secs [[59,59,23,31,11,99,6,365,0,-50400]]
// lhl-case: tm_secs [[0,0,2147483647,0,0,0,0,0,0,0]]
// lhl-case: tm_norm [[125,61,1,1,0,70,4,0,0,0]]
// lhl-case: tm_norm [[2147483647,2147483647,0,0,0,0,0,0,0,0]]
