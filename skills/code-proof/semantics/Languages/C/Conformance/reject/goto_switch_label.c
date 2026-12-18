// expect-reject: in a switch body's statement list
int f(int x) {
  switch (x) {
  case 1:
    x = 4;
  again:
    x--;
    if (x > 2) goto again;
    break;
  default:
    break;
  }
  return x;
}
