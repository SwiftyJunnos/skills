// expect-reject: interfaces and object types
function f(p: { a: number }): number {
  return p.a;
}
