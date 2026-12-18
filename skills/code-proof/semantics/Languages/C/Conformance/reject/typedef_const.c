// expect-reject: typedef of const int outside the slice
typedef const int cint;
int f(cint a) {
  return a;
}
