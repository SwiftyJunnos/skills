// Enumerations (C17 6.7.2.2) at file scope: named, anonymous, inside a
// typedef; the constants are int constants; the enum type's compatible
// integer type is implementation-defined (6.7.2.2p4), on the pinned clang
// `unsigned int` when no constant is negative, else `int`. Conversions in
// and out are the integer rules.
#include <stdbool.h>
#include <stdint.h>

enum { FLAG_LOW = 0x01, FLAG_HIGH = 0x40, FLAG_ALIAS = 0x40 };
enum level { LOW, MID = 5, HIGH, TOP = HIGH * 2 + 1 };
enum sign { NEG = -2, ZERO_ISH, POS };
enum extremes { XMIN = -2147483647 - 1, XMAX = 2147483647 };
typedef enum { RED, GREEN, BLUE } color;
typedef enum shape { CIRCLE = 3, SQUARE = sizeof(int) * 2 } shape_t;
typedef color colour;
struct item { color c; enum level lv; int n; };
static const enum level table[3] = {LOW, MID, TOP};

// The constants' values: implicit ones count on from the previous.
int consts(void) { return LOW + 10 * MID + 100 * HIGH + 1000 * TOP + 100000 * ZERO_ISH; }
// Bit tests with anonymous enum constants.
bool has_high(uint32_t flags) { return (flags & FLAG_HIGH) != 0; }
uint32_t set_both(uint32_t flags) { return flags | FLAG_LOW | FLAG_ALIAS; }
// The compatible type: unsigned int, so -1 converts to UINT_MAX here ...
bool level_gt_m1(enum level l) { return l > -1; }
// ... and int when a constant is negative.
bool sign_gt_m1(enum sign s) { return s > -1; }
// Out of the type: modulo 2^32 for the unsigned one, the value for the int one.
enum level to_level(int x) { return (enum level)x; }
enum sign to_sign(long x) { return (enum sign)x; }
// Arithmetic: unsigned wraps, int overflows.
enum level level_dec(enum level l) { l--; return l; }
enum extremes ext_dec(enum extremes e) { e -= 1; return e; }
// Enum-typed parameters, locals, fields, results, typedef names.
color next_color(color c) {
  color n = c + 1;
  if (n > BLUE) n = RED;
  return n;
}
colour same(colour c) { return c; }
shape_t sides(shape_t s) { return s == CIRCLE ? 0 : 4; }
struct item mk(color c, enum level lv) {
  struct item it = {c, lv, (int)c * 10 + (int)lv};
  return it;
}
int item_key(struct item it) { return it.n + (it.c == GREEN ? 1000 : 0) + (it.lv >= HIGH ? 100 : 0); }
enum level lookup(int i) { return i >= 0 && i < 3 ? table[i] : HIGH; }
// A compound assignment and ++ on an enum-typed variable.
enum level bump(enum level l, int k) {
  l += k;
  l++;
  return l;
}
int sz(void) { return (int)sizeof(enum level) + 10 * (int)sizeof(color); }

// Formerly a rejection program (enum rejected).
enum color2 { RED2, GREEN2 };
int f(int a) {
  return a + GREEN2;
}

// lhl-case: consts []
// lhl-case: has_high [64]
// lhl-case: has_high [63]
// lhl-case: set_both [0]
// lhl-case: level_gt_m1 [0]
// lhl-case: level_gt_m1 [6]
// lhl-case: sign_gt_m1 [0]
// lhl-case: sign_gt_m1 [-2]
// lhl-case: to_level [-1]
// lhl-case: to_level [7]
// lhl-case: to_sign [4294967295]
// lhl-case: to_sign [-5]
// lhl-case: level_dec [0]
// lhl-case: level_dec [6]
// lhl-case: ext_dec [-2147483648]
// lhl-case: ext_dec [0]
// lhl-case: next_color [0]
// lhl-case: next_color [2]
// lhl-case: next_color [4294967295]
// lhl-case: same [1]
// lhl-case: sides [3]
// lhl-case: sides [8]
// lhl-case: mk [1,13]
// lhl-case: item_key [[1,6,5]]
// lhl-case: item_key [[2,0,0]]
// lhl-case: lookup [2]
// lhl-case: lookup [-1]
// lhl-case: bump [4294967294,0]
// lhl-case: bump [1,-3]
// lhl-case: bump [5,2147483647]
// lhl-case: sz []
// lhl-case: f [1]
