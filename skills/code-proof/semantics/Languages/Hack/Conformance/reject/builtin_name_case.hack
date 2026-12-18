// expect-reject: is a builtin of the pinned HHVM
// Function names are case-insensitive: `Is_Array` is `is_array`.
function Is_Array(int $x): int { return $x; }
function f(int $x): int { return Is_Array($x); }
