// expect-reject: a jump into a nested statement
int f(int x) {
  switch (x) {
  case 1:
  again:
    x--;
    if (x > 0) goto again;
    break;
  }
  return x;
}
