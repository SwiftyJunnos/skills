// expect-reject: reserved name errno
struct s { int errno; };
int f(int a) {
  return a;
}
