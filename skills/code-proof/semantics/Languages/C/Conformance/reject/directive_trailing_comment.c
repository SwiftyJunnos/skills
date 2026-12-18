// expect-reject: comment in a preprocessor directive
// A comment after a directive, on its line.
#define N 4 // four
int f(void) { return N; }
