// expect-reject: token outside the slice: QuestionQuestion
function f(?int $x): int { return $x ?? 1; }
