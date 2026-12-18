// A literal of an unsigned type in a static const initializer of a signed
// type (C17 6.4.4.1p5: a hex or octal literal past the signed range is
// unsigned): the conversion is implementation-defined (6.3.1.3p3), and the
// pinned clang wraps it modulo 2^N, as the frontend's constant folder does.
#include <stdint.h>

typedef int32_t sword;

static const int32_t min32 = 0x80000000;
static const sword all_ones = 0xFFFFFFFF;
static const int plain = 037777777777;
static const int16_t min16 = 0x8000u;
static const int8_t neg8 = 0x80u;
static const int64_t min64 = 0x8000000000000000;
static const long big_u = 18446744073709551615u;
static const int32_t masks[4] = {0x80000000, 0xFFFF0000, 0x7FFFFFFFu, 3u};
struct lim { int32_t lo; int16_t s; int64_t w; };
static const struct lim lims = {0xC0000000, 0xFFFE, 0xFFFFFFFFFFFFFFFE};
// The conversion applies to the folded value: -0x1 is UINT_MAX.
static const int32_t neg = -0x1u;

int32_t get_min32(void) { return min32; }
int32_t get_all_ones(void) { return all_ones; }
int get_plain(void) { return plain; }
int16_t get_min16(void) { return min16; }
int8_t get_neg8(void) { return neg8; }
int64_t get_min64(void) { return min64; }
long get_big_u(void) { return big_u; }
int32_t mask(int i) { return masks[i]; }
struct lim get_lims(void) { return lims; }
int32_t get_neg(void) { return neg; }
// INT32_MIN - 1 overflows: the wrapped constant is really negative.
int32_t below(int32_t d) { return min32 - d; }

// lhl-case: get_min32 []
// lhl-case: get_all_ones []
// lhl-case: get_plain []
// lhl-case: get_min16 []
// lhl-case: get_neg8 []
// lhl-case: get_min64 []
// lhl-case: get_big_u []
// lhl-case: mask [0]
// lhl-case: mask [1]
// lhl-case: mask [2]
// lhl-case: mask [3]
// lhl-case: mask [4]
// lhl-case: get_lims []
// lhl-case: get_neg []
// lhl-case: below [0]
// lhl-case: below [1]
// lhl-case: below [-1]
