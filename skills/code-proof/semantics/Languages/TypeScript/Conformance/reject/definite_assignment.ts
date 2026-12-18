// expect-reject: definite assignment assertions (!)
function f(): number {
  let z!: number;
  return z;
}
