// expect-reject: overload signatures
function f(x: number): number;
function f(x: number): number {
  return x;
}
