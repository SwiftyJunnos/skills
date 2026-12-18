// expect-reject: is a builtin of the pinned HHVM
// hh_server accepts a user `is_array` (HHVM's builtin is not in its HHI), but
// HHVM fatals: "Cannot redeclare is_array()".
function is_array(int $x): int { return $x + 1; }
function f(int $x): int { return is_array($x); }
