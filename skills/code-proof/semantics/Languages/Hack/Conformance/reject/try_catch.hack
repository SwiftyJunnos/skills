// expect-reject: try
function f(): int { try { return 1; } catch (Exception $e) { return 2; } }
