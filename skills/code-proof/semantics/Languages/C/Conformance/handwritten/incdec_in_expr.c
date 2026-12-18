// ++ and -- of an integer object inside an expression (FnCtx.e_incdec): hoisted
// before the rest of the statement like a compound assignment; the value is the
// old one (postfix) or the new one (prefix). CMSIS-NN's softmax exp uses
// `mask = (remainder & (1 << shift++)) != 0 ? ~0 : 0;` seven times in a row.
#include <stdint.h>

int bits(int32_t r) {
  int32_t mask = 0;
  int32_t shift = 24;
  int32_t acc = 0;
  { mask = (r & (1 << shift++)) != 0 ? ~0 : 0; acc = acc * 2 + (mask & 1); }
  { mask = (r & (1 << shift++)) != 0 ? ~0 : 0; acc = acc * 2 + (mask & 1); }
  { mask = (r & (1 << shift++)) != 0 ? ~0 : 0; acc = acc * 2 + (mask & 1); }
  return acc * 100 + shift;
}

int post_pre(int a) {
  int x = a;
  int y = x++ * 3;
  int z = ++x * 5;
  int w = 10 - x--;
  int v = --x + 1;
  return y + z + w + v + x;
}

int narrow(int a) {
  uint8_t u = (uint8_t)a;
  int8_t s = (int8_t)a;
  int r = u++ + 1000;
  r = r + 1000 * (int)u;
  int q = --s;
  return r * 1000 + q + (int)s;
}

int idx(int a) {
  int t[4] = {10, 20, 30, 40};
  int i = a;
  int r = t[i++];
  return r + t[i];
}

int overflow_post(int a) {
  int x = a;
  int y = 1 + x++;
  return y;
}

int overflow_pre(int a) {
  int x = a;
  return ++x;
}

// lhl-case: bits [0]
// lhl-case: bits [16777216]
// lhl-case: bits [117440512]
// lhl-case: bits [83886080]
// lhl-case: post_pre [5]
// lhl-case: post_pre [-7]
// lhl-case: narrow [255]
// lhl-case: narrow [-128]
// lhl-case: narrow [127]
// lhl-case: idx [0]
// lhl-case: idx [2]
// lhl-case: idx [3]
// lhl-case: overflow_post [2147483647]
// lhl-case: overflow_post [2147483646]
// lhl-case: overflow_pre [2147483647]
// lhl-case: overflow_pre [-5]
