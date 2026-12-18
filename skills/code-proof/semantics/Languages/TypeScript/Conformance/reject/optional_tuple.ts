// expect-reject: optional and rest tuple elements
function f(p: [number, number?]): number {
  return p.length;
}
