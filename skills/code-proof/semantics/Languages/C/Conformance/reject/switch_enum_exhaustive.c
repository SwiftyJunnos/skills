// expect-reject: switch on an enum covering every constant without default
enum e { A, B };
int f(enum e v) {
  switch (v) { case A: return 1; case B: return 2; }
}
