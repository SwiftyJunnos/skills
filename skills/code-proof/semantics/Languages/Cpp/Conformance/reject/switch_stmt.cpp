// expect-reject: switch statement with a declaration
int f(int x) { switch (int y = x + 1; y) { case 1: return 2; default: return 0; } }
