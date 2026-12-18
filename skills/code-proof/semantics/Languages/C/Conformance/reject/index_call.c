// expect-reject: call in the index of an assigned element
int g(int x) {
  return x;
}
int f(int i) {
  int v[2] = {0};
  v[g(i)] = 1;
  return v[0];
}
