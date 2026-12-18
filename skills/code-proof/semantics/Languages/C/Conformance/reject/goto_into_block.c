// expect-reject: into a block
int f(int a) {
  if (a > 0) goto in;
  {
    a = 3;
  in:
    a++;
  }
  return a;
}
