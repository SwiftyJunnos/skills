// expect-reject: null pointer argument
void set(int *p) { *p = 1; }
int f(int a) {
  set(0);
  return a;
}
