// expect-reject: a jump into a nested statement
int f(int a) {
  if (a > 5)
  in:
    a--;
  if (a > 0) goto in;
  return a;
}
