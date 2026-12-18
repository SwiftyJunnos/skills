// expect-reject: expression is not an integer constant expression
int f(int x, int y) { switch (x) { case y: return 1; default: return 0; } }
