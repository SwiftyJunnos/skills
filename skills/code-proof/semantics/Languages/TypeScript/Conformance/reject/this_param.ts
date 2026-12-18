// expect-reject: this parameters
function f(this: void, x: number): number {
  return x;
}
