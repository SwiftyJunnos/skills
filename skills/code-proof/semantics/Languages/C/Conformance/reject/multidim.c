// expect-reject: multidimensional array
int f(int i) {
  int a[2][2] = {{0}};
  return a[i][0];
}
