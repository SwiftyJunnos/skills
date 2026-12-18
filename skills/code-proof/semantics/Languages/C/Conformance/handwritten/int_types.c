// The integer types other than int on the pinned target (LP64, signed char):
// signed char, short, long, long long, __int128 and their unsigned forms.
// Unsigned arithmetic wraps modulo 2^N; signed overflow, division by zero and
// MIN / -1 are undefined at every width. Operands narrower than int are
// promoted to int first (C17 6.3.1.1p2), so unsigned short * unsigned short is
// a signed multiplication that can overflow; the usual arithmetic conversions
// (6.3.1.8) make a mixed signed/unsigned comparison unsigned.
#include <limits.h>

unsigned uadd(unsigned a, unsigned b) { return a + b; }
unsigned usub(unsigned a, unsigned b) { return a - b; }
unsigned umul(unsigned a, unsigned b) { return a * b; }
unsigned udiv(unsigned a, unsigned b) { return a / b; }
unsigned urem(unsigned a, unsigned b) { return a % b; }
unsigned uneg(unsigned a) { return -a; }
unsigned ubits(unsigned a, unsigned b) { return (a & b) ^ (a | ~b); }

long ladd(long a, long b) { return a + b; }
long lmul(long a, long b) { return a * b; }
long ldiv_(long a, long b) { return a / b; }
long lrem(long a, long b) { return a % b; }
long lneg(long a) { return -a; }
long long lladd(long long a, long long b) { return a + b; }
unsigned long long ullmul(unsigned long long a, unsigned long long b) { return a * b; }
unsigned long ulsub(unsigned long a, unsigned long b) { return a - b; }

// Promotions: the arithmetic of narrow operands is int arithmetic.
int u16mul(unsigned short a, unsigned short b) { return a * b; }
unsigned short u16mul_trunc(unsigned short a, unsigned short b) { return (unsigned short)(a * b); }
int u8add(unsigned char a, unsigned char b) { return a + b; }
unsigned char u8wrap(unsigned char a, unsigned char b) { return a + b; }
int s8neg(signed char a) { return -a; }
int u8not(unsigned char a) { return ~a; }
short s16sub(short a, short b) { return a - b; }

// Conversions (6.3.1.3): to unsigned modulo 2^N; to a signed type that cannot
// represent the value, the pinned clang wraps modulo 2^N.
int to_int(long a) { return (int)a; }
signed char to_s8(int a) { return (signed char)a; }
unsigned char to_u8(int a) { return a; }
unsigned to_u32(long long a) { return a; }
long from_u32(unsigned a) { return a; }
long long from_s8(signed char a) { return a; }
unsigned long long sext(int a) { return a; }
short from_u64(unsigned long long a) { return (short)a; }

// The usual arithmetic conversions.
int mixed_lt(int a, unsigned b) { return a < b; }
int mixed_lt_long(int a, long b) { return a < b; }
int mixed_eq(long long a, unsigned b) { return a == b; }
long mix_sum(int a, unsigned b, long c) { return a + b + c; }
unsigned long long mix_u64(long a, unsigned long long b) { return a - b; }
int u32_vs_neg(unsigned a) { return a > -1; }

// Literals: suffixes and the type of an unsuffixed literal (6.4.4.1p5).
unsigned long long literals(int i) {
  unsigned long long r = 0;
  if (i == 0) r = 4294967295u;
  if (i == 1) r = 0xFFFFFFFFFFFFFFFFull;
  if (i == 2) r = 2147483648;
  if (i == 3) r = 017777777777L;
  if (i == 4) r = 0x80000000;
  if (i == 5) r = 10uL + 20LU + 30ll + 40ULL;
  if (i == 6) r = -1;
  if (i == 7) r = -2147483648;
  return r;
}

// Increments and compound assignments are done in the promoted type and
// converted back.
short inc_short(short a) {
  a++;
  return a;
}
unsigned char dec_u8(unsigned char a) {
  --a;
  return a;
}
unsigned char div_u8(unsigned char a, int b) {
  a /= b;
  return a;
}
unsigned compound_u32(unsigned a, int b) {
  a -= b;
  a *= 3;
  a ^= 0xF0F0F0F0u;
  a >>= 4;
  return a;
}
long compound_long(long a, int b) {
  a += b;
  a %= 1000000007;
  return a;
}
int int_minus_long(int a, long b) {
  a -= b;
  return a;
}

// 128-bit integers.
__int128 i128mul(__int128 a, __int128 b) { return a * b; }
__int128 i128div(__int128 a, __int128 b) { return a / b; }
unsigned __int128 u128mul(unsigned __int128 a, unsigned __int128 b) { return a * b; }
unsigned long long hi64(unsigned long long a, unsigned long long b) {
  return (unsigned long long)(((unsigned __int128)a * b) >> 64);
}
long long i128narrow(__int128 a) { return (long long)a; }

// Aggregates of other integer types.
struct rec { unsigned char tag; long long v; unsigned short w[3]; };
long long rec_sum(struct rec r) { return r.tag + r.v + r.w[0] + r.w[1] + r.w[2]; }
struct rec rec_make(int t) {
  struct rec r = {t, -t, {t, 2 * t, 70000}};
  return r;
}
unsigned long long arr_sum(unsigned long long x) {
  unsigned long long a[4] = {x, x + 1, 18446744073709551615u};
  return a[0] + a[1] + a[2] + a[3];
}

// lhl-case: uadd [4294967295,1]
// lhl-case: uadd [4000000000,500000000]
// lhl-case: usub [0,1]
// lhl-case: umul [65536,65536]
// lhl-case: umul [4294967295,4294967295]
// lhl-case: udiv [4294967295,2]
// lhl-case: udiv [7,0]
// lhl-case: urem [4294967295,10]
// lhl-case: urem [7,0]
// lhl-case: uneg [1]
// lhl-case: uneg [0]
// lhl-case: ubits [3735928559,305419896]
// lhl-case: ladd [9223372036854775807,1]
// lhl-case: ladd [-9223372036854775808,-1]
// lhl-case: ladd [4294967296,4294967296]
// lhl-case: lmul [4294967296,2147483648]
// lhl-case: lmul [4294967296,2147483647]
// lhl-case: ldiv_ [-9223372036854775808,-1]
// lhl-case: ldiv_ [-7,2]
// lhl-case: ldiv_ [7,0]
// lhl-case: lrem [-9223372036854775808,-1]
// lhl-case: lrem [-7,2]
// lhl-case: lneg [-9223372036854775808]
// lhl-case: lneg [-9223372036854775807]
// lhl-case: lladd [9223372036854775806,1]
// lhl-case: lladd [9223372036854775807,1]
// lhl-case: ullmul [4294967296,4294967296]
// lhl-case: ullmul [18446744073709551615,3]
// lhl-case: ulsub [0,1]
// lhl-case: u16mul [65535,65535]
// lhl-case: u16mul [65535,32768]
// lhl-case: u16mul [46340,46340]
// lhl-case: u16mul_trunc [300,300]
// lhl-case: u8add [255,255]
// lhl-case: u8wrap [255,2]
// lhl-case: s8neg [-128]
// lhl-case: u8not [0]
// lhl-case: s16sub [-32768,1]
// lhl-case: s16sub [100,-32700]
// lhl-case: to_int [4294967295]
// lhl-case: to_int [2147483648]
// lhl-case: to_int [-9223372036854775808]
// lhl-case: to_s8 [200]
// lhl-case: to_s8 [-129]
// lhl-case: to_u8 [-1]
// lhl-case: to_u8 [256]
// lhl-case: to_u32 [-1]
// lhl-case: to_u32 [4294967296]
// lhl-case: from_u32 [4294967295]
// lhl-case: from_s8 [-128]
// lhl-case: sext [-1]
// lhl-case: sext [-2147483648]
// lhl-case: from_u64 [18446744073709551615]
// lhl-case: from_u64 [32768]
// lhl-case: mixed_lt [-1,0]
// lhl-case: mixed_lt [1,2]
// lhl-case: mixed_lt_long [-1,0]
// lhl-case: mixed_eq [-1,4294967295]
// lhl-case: mixed_eq [4294967295,4294967295]
// lhl-case: mix_sum [-1,0,0]
// lhl-case: mix_sum [-2,1,5]
// lhl-case: mix_u64 [0,1]
// lhl-case: mix_u64 [-1,0]
// lhl-case: u32_vs_neg [5]
// lhl-case: literals [0]
// lhl-case: literals [1]
// lhl-case: literals [2]
// lhl-case: literals [3]
// lhl-case: literals [4]
// lhl-case: literals [5]
// lhl-case: literals [6]
// lhl-case: literals [7]
// lhl-case: inc_short [32767]
// lhl-case: inc_short [-1]
// lhl-case: dec_u8 [0]
// lhl-case: div_u8 [200,-1]
// lhl-case: div_u8 [200,0]
// lhl-case: div_u8 [200,3]
// lhl-case: compound_u32 [0,1]
// lhl-case: compound_u32 [100,-5]
// lhl-case: compound_long [9223372036854775807,1]
// lhl-case: compound_long [9223372036854775806,1]
// lhl-case: compound_long [-5,-10]
// lhl-case: int_minus_long [0,2147483648]
// lhl-case: int_minus_long [5,-4294967296]
// lhl-case: i128mul [18446744073709551616,18446744073709551616]
// lhl-case: i128mul [-18446744073709551616,9223372036854775808]
// lhl-case: i128mul [-18446744073709551616,9223372036854775807]
// lhl-case: i128mul [-85070591730234615865843651857942052864,2]
// lhl-case: i128mul [-85070591730234615865843651857942052864,-2]
// lhl-case: i128div [-170141183460469231731687303715884105728,-1]
// lhl-case: i128div [-170141183460469231731687303715884105728,3]
// lhl-case: i128div [1,0]
// lhl-case: u128mul [340282366920938463463374607431768211455,340282366920938463463374607431768211455]
// lhl-case: u128mul [18446744073709551616,18446744073709551616]
// lhl-case: hi64 [18446744073709551615,18446744073709551615]
// lhl-case: hi64 [4294967296,4294967296]
// lhl-case: i128narrow [-170141183460469231731687303715884105728]
// lhl-case: i128narrow [18446744073709551615]
// lhl-case: rec_sum [[255,-9223372036854775808,[65535,1,2]]]
// lhl-case: rec_sum [[1,9223372036854775807,[65535]]]
// lhl-case: rec_make [7]
// lhl-case: rec_make [-1]
// lhl-case: arr_sum [5]
// lhl-case: arr_sum [18446744073709551615]
