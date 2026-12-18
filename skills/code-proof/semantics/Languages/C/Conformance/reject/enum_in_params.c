// expect-reject: enum outside file scope
int f(enum { A, B } x) {
  return x == B;
}
