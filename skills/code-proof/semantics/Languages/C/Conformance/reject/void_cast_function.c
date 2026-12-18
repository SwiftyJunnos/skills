// expect-reject: function designator outside a call
void g(void) {}
int f(int a) {
  (void)g;
  return a;
}
