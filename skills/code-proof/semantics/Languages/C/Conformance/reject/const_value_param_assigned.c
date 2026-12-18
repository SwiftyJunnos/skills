// expect-reject: cannot assign to variable 'a' with const-qualified type
int f(const int a) {
  a = 2;
  return a;
}
