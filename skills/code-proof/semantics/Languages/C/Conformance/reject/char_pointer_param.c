// expect-reject: pointer parameter s, of pointer type const char * used other than
int len(const char *s) { return s ? 1 : 0; }
int f(char c) { return len(&c); }
