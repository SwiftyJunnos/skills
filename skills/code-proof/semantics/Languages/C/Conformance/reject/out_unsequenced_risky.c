// expect-reject: unsequenced call and operation that may fail
int bump(int *p) { *p += 1; return 1; }
int f(int a, int b) {
  int c = 0;
  return bump(&c) + a / b;
}
