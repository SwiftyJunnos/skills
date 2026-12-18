// expect-reject: a heredoc or nowdoc string
function f(int $a): int {
  if ($a < 0) {
    throw new Exception(<<<'EOT'
)))
EOT
    );
  }
  return $a;
}
