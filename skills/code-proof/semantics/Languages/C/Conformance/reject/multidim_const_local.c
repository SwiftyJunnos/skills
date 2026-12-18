// expect-reject: multidimensional array
int f(int i) {
  const int t[2][2] = {{1, 2}, {3, 4}};
  return t[i][0];
}
