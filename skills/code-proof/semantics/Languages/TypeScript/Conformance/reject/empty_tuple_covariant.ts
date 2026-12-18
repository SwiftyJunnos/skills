// expect-reject: empty tuple types []
function f(): (number | null)[] {
  const a: [] = [];
  const b: (number | null)[] = a;
  b.push(null);
  return a;
}
