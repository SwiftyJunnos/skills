// expect-reject: does not compile
int f(int x) { switch (int y = x) { case 1: return y; default: return 0; } }
