// expect-reject: only static const objects at file scope
const int limit = 10;
int f(int a) {
  return a < limit;
}
