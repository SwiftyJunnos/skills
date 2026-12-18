// expect-reject: is a builtin of the pinned HHVM
// `_` (gettext's alias) is a global builtin: HHVM fatals "Cannot redeclare _()".
function _(int $x): int { return $x; }
function f(int $x): int { return _($x); }
