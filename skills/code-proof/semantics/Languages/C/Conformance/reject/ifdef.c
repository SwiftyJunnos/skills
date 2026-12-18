// expect-reject: preprocessor directive #ifdef
#ifdef X
int g(void) { return 1; }
#endif
int f(int a) {
  return a;
}
