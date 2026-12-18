// expect-reject: register on an object of type int[2]
// Using a register array's value is undefined (C17 6.3.2.1p3); clang
// compiles a sizeof of it silently.
int f(void) {
  register int a[2] = { 1, 2 };
  return (int)sizeof a;
}
