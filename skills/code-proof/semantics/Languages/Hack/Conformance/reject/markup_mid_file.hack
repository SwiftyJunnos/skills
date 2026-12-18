// expect-reject: a <?hh header or markup
// An opening tag after code is markup too (DIVERGENCES.md: the tag check is at code
// positions, not just the file start); HHVM rejects it as well.
function f(int $x): int {
  return $x + 1;
}
<?hh
