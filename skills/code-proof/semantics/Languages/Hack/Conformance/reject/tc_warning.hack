// expect-reject: does not typecheck (hh_server): Invalid comparison
function f(int $k): int { return $k === null ? 1 : 2; }
