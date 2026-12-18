// expect-reject: declaration jumped over by a case label
int f(int x) {
  switch (x) {
    int y;
    case 1: y = 2; return y;
    default: return 0;
  }
}
