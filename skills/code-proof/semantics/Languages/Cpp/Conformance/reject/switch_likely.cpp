// expect-reject: attribute
int f(int x) {
  switch (x) {
    [[likely]] case 0: return 1;
    default: return 2;
  }
}
