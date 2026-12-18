// expect-reject: address of an array element
void set(int *p) { *p = 1; }
int f(int i) {
  int a[2] = {0, 0};
  set(&a[i]);
  return a[0];
}
