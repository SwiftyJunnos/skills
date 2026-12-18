// expect-reject: is a builtin of the pinned HHVM
// A name of a builtin directly in namespace HH (auto-imported: `HH\array_key_cast`).
function array_key_cast(int $x): int { return $x; }
function f(int $x): int { return array_key_cast($x); }
