// expect-reject: nested function declarations
function f(x: number): number {
  function g(a: number): number {
    return a + 1;
  }
  return g(x);
}
