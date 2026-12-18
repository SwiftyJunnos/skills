// expect-reject: line 3: TypeScript comment directive ts-ignore
function f(): number {
  // @ts-ignore
  return true;
}
