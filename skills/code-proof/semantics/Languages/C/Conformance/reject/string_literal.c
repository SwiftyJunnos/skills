// expect-reject: string literals
int f(void) {
  return sizeof("ab") == 3;
}
