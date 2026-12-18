// expect-reject: duplicate case value
enum e { A = 1, B = 1 };
int f(int x) { switch (x) { case A: return 1; case B: return 2; default: return 0; } }
