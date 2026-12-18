// expect-reject: empty tuple types []
function f(x: number[] | []): number {
  return x.length;
}
