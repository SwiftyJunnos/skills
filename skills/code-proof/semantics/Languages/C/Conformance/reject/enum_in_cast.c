// expect-reject: enum outside file scope
int f(int a) {
  return (enum { A, B })a;
}
