// expect-reject: goto
int f(int x) { if (x) goto done; return 1; done: return 2; }
