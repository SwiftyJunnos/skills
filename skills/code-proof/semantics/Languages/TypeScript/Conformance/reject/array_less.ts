// expect-reject: operand of < of type arr
function f(a: number[], b: number[]): boolean {
  return a < b;
}
