// Character literals ([lex.ccon]): type char (signed by the pin), one plain
// character or a simple escape; in arithmetic (promoted to int), comparisons,
// array initializers, switch labels and conversions.
#include <cstdint>

char letter(int32_t i) {
  char cs[6] = {'a', 'Z', '0', ' ', '~', '!'};
  return cs[i];
}

int32_t escapes(int32_t i) {
  char es[12] = {'\n', '\t', '\v', '\b', '\r', '\f', '\a', '\0', '\\', '\'', '\"', '\?'};
  return es[i];
}

int32_t digit_value(char c) {
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'f') return c - 'a' + 10;
  if (c >= 'A' && c <= 'F') return c - 'A' + 10;
  return -1;
}

char upper(char c) {
  if (c >= 'a' && c <= 'z') return static_cast<char>(c - ('a' - 'A'));
  return c;
}

int32_t vowel(char c) {
  switch (c) {
    case 'a': case 'e': case 'i': case 'o': case 'u': return 1;
    case 'y': return 2;
    default: return 0;
  }
}

int32_t char_mix(int32_t k) {
  uint8_t u = 'x';
  int64_t w = '"';
  bool b = '\0';
  char c = 'A' + k;            // int converted to char: wraps at 127
  return u + static_cast<int32_t>(w) + b + c;
}

char wrap_char(int32_t k) {
  char c = 'z';
  c += k;                      // promoted to int and converted back
  return c;
}

// lhl-case: letter [0]
// lhl-case: letter [1]
// lhl-case: letter [2]
// lhl-case: letter [3]
// lhl-case: letter [4]
// lhl-case: letter [5]
// lhl-case: letter [6]
// lhl-case: escapes [0]
// lhl-case: escapes [1]
// lhl-case: escapes [2]
// lhl-case: escapes [3]
// lhl-case: escapes [4]
// lhl-case: escapes [5]
// lhl-case: escapes [6]
// lhl-case: escapes [7]
// lhl-case: escapes [8]
// lhl-case: escapes [9]
// lhl-case: escapes [10]
// lhl-case: escapes [11]
// lhl-case: digit_value [48]
// lhl-case: digit_value [57]
// lhl-case: digit_value [99]
// lhl-case: digit_value [70]
// lhl-case: digit_value [103]
// lhl-case: digit_value [-1]
// lhl-case: upper [97]
// lhl-case: upper [122]
// lhl-case: upper [65]
// lhl-case: upper [-100]
// lhl-case: vowel [97]
// lhl-case: vowel [117]
// lhl-case: vowel [121]
// lhl-case: vowel [98]
// lhl-case: char_mix [0]
// lhl-case: char_mix [62]
// lhl-case: char_mix [63]
// lhl-case: char_mix [-200]
// lhl-case: wrap_char [5]
// lhl-case: wrap_char [6]
// lhl-case: wrap_char [-250]
