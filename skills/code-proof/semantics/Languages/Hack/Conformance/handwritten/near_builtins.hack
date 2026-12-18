// Names next to builtins of the pinned HHVM (is_array, count, _, invariant,
// array_key_cast) are not builtins: accepted, and both sides agree.

function is_array_(int $x): int { return $x + 1; }
function is_arrays(int $x): int { return is_array_($x) + 1; }
function count_of(int $x): int { return $x; }
function _x(int $x): int { return -$x; }
function invariant_ok(int $x): int { return _x($x) + count_of($x); }
function array_key_casts(int $x): int { return is_arrays($x) + invariant_ok($x); }

// lhl-case: is_arrays [1]
// lhl-case: invariant_ok [5]
// lhl-case: array_key_casts [9223372036854775807]
