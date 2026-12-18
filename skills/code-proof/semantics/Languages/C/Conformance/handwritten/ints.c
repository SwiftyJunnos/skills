// int arithmetic of the pinned target: 32-bit two's complement, signed
// overflow, division by zero, INT_MIN / -1, and shifts by a negative count or
// by 32 or more are undefined; >> of a negative value is arithmetic
// (implementation-defined, fixed by the pin); / and % truncate toward zero.
#include <limits.h>

int add(int a, int b) { return a + b; }
int sub(int a, int b) { return a - b; }
int mul(int a, int b) { return a * b; }
int quot(int a, int b) { return a / b; }
int rem(int a, int b) { return a % b; }
int neg(int a) { return -a; }
int shr(int a, int b) { return a >> b; }
int bits(int a, int b) { return (a & b) ^ (a | ~b); }
int plus(int a) { return +a; }

int mixed(int a) {
  int x = a;
  x += 5;
  x -= 2;
  x *= 3;
  x /= 2;
  x %= 1000;
  x &= 0x7ff;
  x |= 010;
  x ^= 3;
  x >>= 1;
  x++;
  ++x;
  x--;
  --x;
  return x;
}

int limits(int a) {
  return a == 0 ? INT_MAX : INT_MIN + a;
}

// lhl-case: add [2147483646,1]
// lhl-case: add [2147483647,1]
// lhl-case: add [-2147483648,-1]
// lhl-case: sub [-2147483647,1]
// lhl-case: sub [-2147483648,1]
// lhl-case: sub [0,-2147483648]
// lhl-case: mul [65536,32767]
// lhl-case: mul [65536,32768]
// lhl-case: mul [-1,-2147483648]
// lhl-case: quot [7,-2]
// lhl-case: quot [-7,2]
// lhl-case: quot [1,0]
// lhl-case: quot [-2147483648,-1]
// lhl-case: quot [-2147483648,1]
// lhl-case: rem [7,-2]
// lhl-case: rem [-7,2]
// lhl-case: rem [5,0]
// lhl-case: rem [-2147483648,-1]
// lhl-case: neg [-2147483647]
// lhl-case: neg [-2147483648]
// lhl-case: shr [-8,1]
// lhl-case: shr [-1,31]
// lhl-case: shr [2147483647,30]
// lhl-case: shr [1,32]
// lhl-case: shr [1,-1]
// lhl-case: bits [12,10]
// lhl-case: bits [-1,0]
// lhl-case: bits [-2147483648,2147483647]
// lhl-case: plus [-5]
// lhl-case: mixed [0]
// lhl-case: mixed [123456]
// lhl-case: mixed [-99999]
// lhl-case: mixed [2147483645]
// lhl-case: limits [0]
// lhl-case: limits [1]
