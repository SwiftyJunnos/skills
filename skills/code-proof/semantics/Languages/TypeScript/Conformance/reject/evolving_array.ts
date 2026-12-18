// expect-reject: a value of a type containing any
function f(x: number): number[] {
  const acc = [];
  acc.push(x);
  return acc;
}
