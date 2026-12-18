// Shifts (C17 6.5.7): each operand is promoted on its own and the result has
// the promoted left operand's type. Undefined: a count that is negative or at
// least the width; for <<, a negative signed left operand, or a signed result
// that is not representable (unlike C++20, which defines both). >> of a
// negative value is arithmetic (implementation-defined, fixed by the pin).
// Compound <<= and >>= shift in the promoted type and convert back.
int shl(int a, int b) { return a << b; }
unsigned ushl(unsigned a, int b) { return a << b; }
long lshl(long a, int b) { return a << b; }
unsigned long long ullshl(unsigned long long a, unsigned b) { return a << b; }
int u8shl(unsigned char a, int b) { return a << b; }
int s8shl(signed char a, int b) { return a << b; }
unsigned u32shr(unsigned a, long b) { return a >> b; }
long long sar(long long a, int b) { return a >> b; }
int count_long(int a, long long b) { return a << b; }
unsigned __int128 u128shl(unsigned __int128 a, int b) { return a << b; }
__int128 i128shl(__int128 a, int b) { return a << b; }
__int128 i128shr(__int128 a, int b) { return a >> b; }

unsigned char shl_assign_u8(unsigned char a, int b) {
  a <<= b;
  return a;
}
short shl_assign_short(short a, int b) {
  a <<= b;
  return a;
}
unsigned shr_assign(unsigned a, unsigned char b) {
  a >>= b;
  return a;
}
long long shl_assign_ll(long long a, int b) {
  a <<= b;
  return a;
}

// A bit-reversal loop and a 64-bit mask built with shifts.
unsigned reverse(unsigned x) {
  unsigned r = 0;
  for (int i = 0; i < 32; i++) {
    r = (r << 1) | (x & 1u);
    x >>= 1;
  }
  return r;
}
unsigned long long mask(int lo, int hi) {
  return ((1ull << (hi - lo)) - 1) << lo;
}

// lhl-case: shl [1,30]
// lhl-case: shl [1,31]
// lhl-case: shl [-1,1]
// lhl-case: shl [-1,0]
// lhl-case: shl [0,31]
// lhl-case: shl [1,32]
// lhl-case: shl [1,-1]
// lhl-case: shl [3,30]
// lhl-case: shl [1073741823,1]
// lhl-case: ushl [4294967295,4]
// lhl-case: ushl [1,31]
// lhl-case: ushl [1,32]
// lhl-case: ushl [1,-1]
// lhl-case: lshl [1,62]
// lhl-case: lshl [1,63]
// lhl-case: lshl [-4,2]
// lhl-case: lshl [1,64]
// lhl-case: ullshl [18446744073709551615,63]
// lhl-case: ullshl [1,64]
// lhl-case: u8shl [255,23]
// lhl-case: u8shl [255,24]
// lhl-case: u8shl [1,31]
// lhl-case: s8shl [-1,1]
// lhl-case: s8shl [127,24]
// lhl-case: u32shr [4294967295,31]
// lhl-case: u32shr [4294967295,32]
// lhl-case: u32shr [8,-1]
// lhl-case: sar [-9223372036854775808,63]
// lhl-case: sar [-7,1]
// lhl-case: sar [7,64]
// lhl-case: count_long [1,4294967297]
// lhl-case: count_long [1,3]
// lhl-case: u128shl [1,127]
// lhl-case: u128shl [3,127]
// lhl-case: u128shl [1,128]
// lhl-case: i128shl [1,126]
// lhl-case: i128shl [1,127]
// lhl-case: i128shl [-1,1]
// lhl-case: i128shr [-170141183460469231731687303715884105728,127]
// lhl-case: i128shr [-1,0]
// lhl-case: shl_assign_u8 [255,4]
// lhl-case: shl_assign_u8 [1,31]
// lhl-case: shl_assign_u8 [1,32]
// lhl-case: shl_assign_short [16384,1]
// lhl-case: shl_assign_short [-1,4]
// lhl-case: shl_assign_short [1,31]
// lhl-case: shr_assign [4294967295,31]
// lhl-case: shr_assign [4294967295,32]
// lhl-case: shl_assign_ll [1,62]
// lhl-case: shl_assign_ll [2,62]
// lhl-case: reverse [1]
// lhl-case: reverse [3735928559]
// lhl-case: mask [4,12]
// lhl-case: mask [0,63]
// lhl-case: mask [0,64]
