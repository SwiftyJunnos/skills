// expect-reject: integer literal of type long converted to int
int g(int x) { switch (x) { case 0x100000002L: return 2; default: return 0; } }
