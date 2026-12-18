// expect-reject: sizeof of a variable length array
int f(int n) {
  return (int)sizeof(int[n]);
}
