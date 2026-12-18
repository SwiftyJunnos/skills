// expect-reject: declare (DeclareKeyword)
declare function g(): number;
function f(): number {
  return g();
}
