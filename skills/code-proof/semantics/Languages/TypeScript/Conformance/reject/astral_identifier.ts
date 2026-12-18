// expect-reject: only ASCII letters, digits and _
function 𝒇(): number {
  return 1;
}
function f(): number {
  return 𝒇();
}
