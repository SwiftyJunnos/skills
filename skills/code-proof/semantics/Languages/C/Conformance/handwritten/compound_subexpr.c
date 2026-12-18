// Compound assignment as a subexpression (C17 6.5.16): its value is the left
// operand's value after the assignment, at the left operand's type; the
// update itself is a side effect sequenced only by the statement. Admitted
// where the order is not observable: the modified object is named nowhere
// else in the statement (modifying an object and reading or modifying it
// unsequenced is undefined, C17 6.5p2; reject/compound_sub_*.c).
#include <stdint.h>

int32_t shift_into(int32_t a, int32_t b) {
  a += (b >>= 2);
  return a * 1000 + b;
}

int32_t init_value(int32_t a) {
  int32_t r = (a *= 3) + 1;
  return r - a;
}

int32_t ret_value(int32_t a, int32_t b) {
  return (a -= b) * 2;
}

uint8_t narrow(uint8_t c, int32_t d) {
  int32_t r = (c += d);
  return (uint8_t)(r + c);
}

int32_t elements(int32_t i, int32_t v) {
  int32_t t[3] = {1, 2, 3};
  int32_t s = (t[i] += v) + 100;
  return s * 10 + t[0] + t[1] + t[2];
}

struct bits { unsigned int lo : 4; signed int hi : 4; };

int32_t bitfield_value(int32_t a) {
  struct bits b = {15, 7};
  int32_t r = (b.lo += a);
  int32_t s = (b.hi += a);
  return r * 100 + s * 10 + b.lo - b.hi;
}

int32_t chained(int32_t a, int32_t b, int32_t c) {
  a += (b *= (c -= 1));
  return a + b + c;
}

int32_t in_if(int32_t a, int32_t b) {
  if ((a <<= b) > 100) {
    return a;
  }
  return -a;
}

int64_t widen(int64_t acc, int32_t x) {
  acc += (x /= 2);
  return acc * 10 + x;
}

// lhl-case: shift_into [1,8]
// lhl-case: shift_into [1,-1]
// lhl-case: shift_into [2147483647,4]
// lhl-case: init_value [5]
// lhl-case: init_value [715827883]
// lhl-case: ret_value [10,3]
// lhl-case: ret_value [-2147483648,1]
// lhl-case: ret_value [1073741824,0]
// lhl-case: narrow [250,10]
// lhl-case: narrow [1,-2]
// lhl-case: elements [1,5]
// lhl-case: elements [3,5]
// lhl-case: elements [0,2147483647]
// lhl-case: bitfield_value [1]
// lhl-case: bitfield_value [-1]
// lhl-case: bitfield_value [9]
// lhl-case: chained [1,2,3]
// lhl-case: chained [0,65536,32769]
// lhl-case: in_if [7,4]
// lhl-case: in_if [1,1]
// lhl-case: in_if [1,31]
// lhl-case: in_if [-1,1]
// lhl-case: widen [9223372036854775807,1]
// lhl-case: widen [9223372036854775807,3]
// lhl-case: widen [5,-7]
