# The code-proof skill's Lean semantics (flight lane)

Executable Lean semantics for real programming languages, checked like compilers: the target the code-proof skill's flight lane translates code into and proves properties over. Included within the skill (`skills/code-proof/semantics/`); `../PINS.toml` records the source commit.

**These semantics and frontends are bootstrapped examples, in no way complete.** They are meant to help an agent get started extending them for the code under check.

## Languages

Every rule must match the pinned reference implementation (`Languages/<Lang>/oracle.toml`) on conformance programs and generated programs (`ci/check.sh <Lang>`). Each language provides a README, its frontend's classification of the entire AST (`Frontend/FEATURES.md`), and a divergences log (`DIVERGENCES.md`); Rust, the least complete, provides only the divergences log.

| Language | Directory | Reference implementation | CI |
|---|---|---|---|
| C (C17) | [`Languages/C`](Languages/C) | clang 21.1.0 | yes |
| C++ (C++20 slice) | [`Languages/Cpp`](Languages/Cpp) | clang++ 21.1.0 | yes |
| C# | [`Languages/CSharp`](Languages/CSharp) | .NET SDK 10.0.401 | yes |
| Erlang | [`Languages/Erlang`](Languages/Erlang) | Erlang/OTP 29.1.1 | yes |
| Go | [`Languages/Go`](Languages/Go) | gc 1.27.2 | yes |
| Hack | [`Languages/Hack`](Languages/Hack) | HHVM 6.79.0-dev | no: the pinned build is not a public download; re-pin `oracle.toml` to an HHVM you have |
| Java | [`Languages/Java`](Languages/Java) | Temurin OpenJDK 25.0.4.1 | yes |
| JavaScript | [`Languages/JavaScript`](Languages/JavaScript) | Node 24.21.0 | yes |
| Kotlin | [`Languages/Kotlin`](Languages/Kotlin) | Kotlin/JVM 2.4.21 | yes |
| OCaml | [`Languages/OCaml`](Languages/OCaml) | ocamlopt 5.5.1 | yes |
| PTX | [`Languages/Ptx`](Languages/Ptx) | PTX ISA 8.8 (a GPU) | the GPU-free gates |
| Python | [`Languages/Python`](Languages/Python) | CPython 3.12.15 | yes |
| Rust | [`Languages/Rust`](Languages/Rust) | rustc 1.98.1 | unit tests only: no integer arithmetic, README, `FEATURES.md` or differential harness yet |
| Swift | [`Languages/Swift`](Languages/Swift) | Swift 6.4.0 | yes |
| TypeScript | [`Languages/TypeScript`](Languages/TypeScript) | tsc 7.0.2 | yes |

For another language, or a missing part of one, the skill proposes a trusted suite for human approval, then builds the semantics and a mechanical translator ([`../references/new-language.md`](../references/new-language.md)).

## Layout

```
Core/  CoreTests/  Proofs/   shared, language-independent: values, outcomes, control flow, ghost
                             event trace, fuel; proof infrastructure (symbolic execution, loop
                             rules, fuel monotonicity, erasure, composition)
Languages/<Lang>/            Semantics/, Lib/ (library models), Proofs/, Tests/, Frontend/
                             (compiler AST -> Lean, fail-closed), Conformance/, oracle.toml,
                             DIVERGENCES.md; _template/ is the skeleton of a new language
tools/                       shared drivers: difftest (langdriver), mutation (langmutate),
                             mutation testing of seed programs (muta-assist, tools/MUTA_ASSIST.md)
ci/                          the gates (ci/check.sh [<Lang>]), pins, corpus fetch
corpora/                     manifests for external suites (pinned; fetched, never vendored)
```

Each language resides under `Languages/<Lang>/` and depends solely on `Core/` and `Proofs/`. [`AGENTS.md`](AGENTS.md) contains the rules for changing the semantics.

## Build and test the semantics

```bash
lake build
ci/check.sh C                  # one language's gates, against its pinned implementation
ci/check.sh Cpp                # C++: the pinned clang++ ($LEANSEM_CPP, Languages/Cpp/Frontend/toolchain.py)
```

`ci/check.sh` without a language argument runs all languages, including Hack, which requires its pinned HHVM. Invoke the scripts with `bash`, because some mounts are noexec.

Execute these from this directory. The skill's flight lane builds it as a Lake package (`../flight/FLIGHT.md`).
