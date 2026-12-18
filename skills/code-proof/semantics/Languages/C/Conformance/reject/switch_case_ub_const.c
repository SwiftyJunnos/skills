// expect-reject: constant initializer with undefined behaviour
int f(int x) { switch (x) { case 1 << 31: return 1; default: return 0; } }
