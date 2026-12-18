// expect-reject: loop condition
int down(int *p) { *p -= 1; return *p > 0; }
int f(int a) {
  int n = 0;
  while (down(&a)) n++;
  return n;
}
