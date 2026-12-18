// expect-reject: integer literal of type unsigned int converted to int
int f(int x) { switch (x) { case 0x80000000: return 1; default: return 0; } }
