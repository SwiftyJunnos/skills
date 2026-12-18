// A caller-provided output buffer written by index (README, "Pointer
// walks"): an unsigned-to-decimal routine in the style of a database's
// integer formatting, `ultoa_n(uint32_t value, char *a)`, writing the
// digits to a[0..len-1] (no terminator; character literals are outside the
// slice, so '0' is 48) and returning len. The caller's buffer is a whole
// local array, written at an offset too; a buffer too short for the value
// is written past its end: `ub` exactly where the sanitized build reports
// it. The caller reads the digits back as a number.
#include <stdint.h>

static int32_t decimal_length(uint32_t v) {
  int32_t n = 1;
  while (v >= 10) {
    v /= 10;
    n++;
  }
  return n;
}

static int32_t ultoa_n(uint32_t value, char *a) {
  int32_t olength, i = 0;
  if (value == 0) {
    *a = 48;
    return 1;
  }
  olength = decimal_length(value);
  while (value >= 10) {
    uint32_t c = value % 10;
    value /= 10;
    a[olength - i - 1] = (char)(48 + c);
    i++;
  }
  a[olength - i - 1] = (char)(48 + value);
  return olength;
}

// The digits back as a number, and the length, from a 10-byte buffer.
int64_t fmt(uint32_t v) {
  char buf[10] = {0};
  int32_t n = ultoa_n(v, buf);
  int64_t r = 0;
  for (int32_t i = 0; i < n; i++) r = r * 10 + (buf[i] - 48);
  return r * 100 + n;
}

// A buffer of 4 bytes: five or more digits write past it.
int64_t fmt_short(uint32_t v) {
  char buf[4] = {0, 0, 0, 0};
  int32_t n = ultoa_n(v, buf);
  return (int64_t)n * 100000 + buf[0] * 1000 + buf[3];
}

// Two numbers into one buffer, the second at the offset after the first.
int64_t fmt_two(uint32_t a, uint32_t b) {
  char buf[12] = {0};
  int32_t n = ultoa_n(a, buf);
  int32_t m = ultoa_n(b, &buf[n]);
  int64_t r = 0;
  for (int32_t i = 0; i < n + m; i++) r = r * 10 + (buf[i] - 48);
  return r;
}

// lhl-case: fmt [0]
// lhl-case: fmt [7]
// lhl-case: fmt [10]
// lhl-case: fmt [4294967295]
// lhl-case: fmt [1000000000]
// lhl-case: fmt_short [0]
// lhl-case: fmt_short [1234]
// lhl-case: fmt_short [12345]
// lhl-case: fmt_two [12, 345]
// lhl-case: fmt_two [4294967295, 9]
// lhl-case: fmt_two [4294967295, 99]
// lhl-case: fmt_two [4294967295, 999]
