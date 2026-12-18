// expect-reject: labels (LabeledStatement)
function f(): number {
  outer: for (;;) {
    break outer;
  }
  return 1;
}
