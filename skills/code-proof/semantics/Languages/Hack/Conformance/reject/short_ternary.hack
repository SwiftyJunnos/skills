// expect-reject: token outside the slice: QuestionColon
function f(?int $x): int { $y = $x ?: 1; return 1; }
