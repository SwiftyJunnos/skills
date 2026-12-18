// expect-reject: numeric literal 1e999 (only decimal integers)
function f(): boolean {
  return 1e999 === 1e999;
}
