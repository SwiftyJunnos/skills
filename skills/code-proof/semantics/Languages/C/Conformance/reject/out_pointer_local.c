// expect-reject: pointer parameter p
void set(int *p) {
  int *q = p;
  *q = 1;
}
int f(int a) { set(&a); return a; }
