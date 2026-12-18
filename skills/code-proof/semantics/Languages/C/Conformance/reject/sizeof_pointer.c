// expect-reject: used other than as *p, p->m or an argument
int f(int *p) {
  return (int)sizeof p;
}
int g(int a) { return f(&a); }
