// expect-reject: a value of a type containing any
function f(x: number): number {
  let y;
  y = x;
  return y;
}
