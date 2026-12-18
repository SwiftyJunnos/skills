% expect-reject: attribute compile (only {inline, [F/A, ...]} or {no_auto_import, [F/A, ...]})
-module(compile_other).
-compile(export_all).
f() -> 1.
