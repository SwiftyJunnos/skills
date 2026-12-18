// <ctype.h> isdigit and isspace in the C locale (added for libfixmath's fix16_from_str):
// glibc's macros read its classification table; the translation calls c::isdigit / c::isspace,
// whose values (2048, 8192 or 0) must agree with glibc's for EOF and every unsigned char value.
// Character constants of one plain character or a simple escape are ints (C17 6.4.4.4p10).
// An argument neither EOF nor an unsigned char value is undefined (C17 7.4p1): the model says ub,
// glibc returns a table entry and no sanitizer reports it, so such arguments have no case here
// (README "ctype": the model is stricter than glibc there, which only strengthens a no-ub proof).
#include <ctype.h>
#include <stdint.h>

int32_t digit_value(int c) { return isdigit(c); }
int32_t space_value(int c) { return isspace(c); }

int32_t count_digits(int lo, int hi) {
  int32_t n = 0;
  for (int c = lo; c <= hi; c++)
    if (isdigit(c)) n++;
  return n;
}

int32_t space_mask(void) {
  int32_t m = 0;
  for (int c = 0; c < 64; c++)
    if (isspace(c)) m = m * 3 + c;
  return m;
}

int32_t parse_digits(uint32_t a, uint32_t b, uint32_t c) {
  unsigned char s[3] = { (unsigned char)a, (unsigned char)b, (unsigned char)c };
  int32_t v = 0;
  for (int i = 0; i < 3; i++) {
    if (isspace(s[i])) continue;
    if (!isdigit(s[i])) return -1;
    v = v * 10 + (s[i] - '0');
  }
  return v;
}

int32_t chars(int k) {
  switch (k) {
    case 0: return '0';
    case 1: return 'A' + '\n';
    case 2: return '\0' + '\t' + '\v' + '\f' + '\r';
    case 3: return '\\' * 2 + '\'' + '"' + '?';
    case 4: return '\a' + '\b' + ' ';
    default: return '~' - '!';
  }
}

static const int32_t table[3] = { '-', '+', '.' };
int32_t table_char(int i) { return (i >= 0 && i < 3) ? table[i] : ','; }

// lhl-case: digit_value [48]
// lhl-case: digit_value [57]
// lhl-case: digit_value [47]
// lhl-case: digit_value [58]
// lhl-case: digit_value [-1]
// lhl-case: digit_value [0]
// lhl-case: digit_value [255]
// lhl-case: digit_value [176]
// lhl-case: space_value [32]
// lhl-case: space_value [9]
// lhl-case: space_value [13]
// lhl-case: space_value [14]
// lhl-case: space_value [8]
// lhl-case: space_value [160]
// lhl-case: space_value [133]
// lhl-case: space_value [-1]
// lhl-case: count_digits [-1,255]
// lhl-case: count_digits [40,60]
// lhl-case: count_digits [-1,-1]
// lhl-case: space_mask []
// lhl-case: parse_digits [49,50,51]
// lhl-case: parse_digits [32,55,32]
// lhl-case: parse_digits [49,120,51]
// lhl-case: parse_digits [178,48,48]
// lhl-case: parse_digits [9,10,48]
// lhl-case: chars [0]
// lhl-case: chars [1]
// lhl-case: chars [2]
// lhl-case: chars [3]
// lhl-case: chars [4]
// lhl-case: chars [5]
// lhl-case: table_char [0]
// lhl-case: table_char [2]
// lhl-case: table_char [7]
