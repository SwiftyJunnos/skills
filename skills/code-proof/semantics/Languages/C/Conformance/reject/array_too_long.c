// expect-reject: array length 4097 outside 1..4096
int f(int i) {
  int a[4097] = {0};
  return a[i];
}
