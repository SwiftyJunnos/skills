// expect-reject: read beside the call
int bump(int *p) { *p += 1; return 10; }
int f(int a) {
  a = bump(&a);
  return a;
}
