# Pinning the reference implementation

The semantics fixes implementation-defined behaviour to a particular compiler or runtime and target in `semantics/Languages/<Lang>/oracle.toml`. That choice carries weight only when it matches the actual implementation, flags, and target that production builds or runs against. Derive those details from the build system rather than from memory or defaults.

For every language, capture the following in `.code-proof/flight/oracle/oracle.overlay.toml`:

- the implementation together with its precise version, taken from the tool's own report, such as `go version`, `python3 -VV`, or `rustc -vV`;
- the language standard or edition in use;
- flags and settings capable of altering meaning, including overflow checks, signedness, observable optimisation, `GOARCH`, `GOEXPERIMENT`, and `PYTHONHASHSEED`;
- the target;
- the build mode that production ships, as confirmed by the human.

When the language is ready or lacking, compare the record against `semantics/Languages/<Lang>/oracle.toml`. If no such file exists yet, this record becomes that file (`missing`), following `new-language.md`. Worked examples follow: C and C++ derived from a compilation database, compiled languages lacking one, and interpreted languages. C is a separate language under `Languages/C/oracle.toml` — clang, `-std=c17`, its own flags — so pin a C target the same way, the script picking a `.c` entry if no C++ entry exists, and compare against that file rather than the C++ pin (`Languages/Cpp/oracle.toml`, the folder preflight names for C++).

## C and C++ from a compilation database

```bash
bash scripts/cdb-oracle-pin.sh --mode <production mode> --label <target> --out .code-proof/flight/oracle \
  path/to/compile_commands.json [file.cpp]
```

Feed this script the JSON Compilation Database produced by the production build: CMake emits it when configured with `-DCMAKE_EXPORT_COMPILE_COMMANDS=ON`, Bear captures it from any Make build through `bear -- make`, and most build systems are able to export one. A script tailored to a particular build system may generate the database first and then invoke this script.

What it does:

1. **Database.** It duplicates the file into `--out` after converting each `directory` value to an absolute form; relative values are interpreted against `--root`, which falls back to the folder containing the database.
2. **One entry.** It selects the named source file, or failing that the earliest `.cpp`/`.cc` entry, or failing that the earliest `.c` entry. Argsfiles introduced by `@file` are expanded in relation to the entry's `directory`, exposing every flag.
3. **Facts** (`scripts/oracle_pin.py`).
   - The compiler: the earliest argument resembling a C/C++ compiler, once any launcher such as `ccache`, `env`, or a wrapper script has been stripped away.
   - Extracting the compiler version involves running it from the entry's directory, since wrappers interpret relative paths in that location.
   - The `-std` value, target triple derived from `--target` or from `-dumpmachine` combined with the entry's flags, meaning-changing flags, and both `-D` and `-I` settings.
4. **Outputs** in `--out`:
   - `oracle.overlay.toml`: the record described earlier, augmented with an `[implementation_defined]` section awaiting completion for matters such as char signedness and data model, while right shift and two's complement are settled by C++20;
   - `compile_commands.json`: the database itself, every `directory` absolute;
   - `oracle-modes.sh PROGRAM.cpp`: production compiler and flags exercised at `-O0`, `-O2`, and under UBSan (`-O1 -fsanitize=undefined -fno-sanitize-recover=all`) for differential testing. Because certain builds introduce link flags solely during linking, those flags never appear in the database, so supply them through `ORACLE_LINK_FLAGS`, for example using the `link_flags` of the toolchain profile named by `$LEANSEM_CPP_TOOLCHAIN` (`semantics/Languages/Cpp/Frontend/toolchain.py`).

Afterward, contrast the result with the corresponding language pin: `Languages/C/oracle.toml` for C and, for C++, the `oracle.toml` of the folder preflight names (`Languages/Cpp/oracle.toml`). Escalate to the human as a **STOP** whenever any condition below arises:

- a compiler differing from the pinned one or a version differing from the pinned version;
- a `std` differing from the pinned value;
- a target differing from the pinned value;
- a semantic flag left unpinned by the semantics, such as `-funsigned-char`, `-fwrapv`, `-fno-strict-aliasing`, or `-fno-exceptions`.

Resolution requires either a fresh semantics pin, which needs maintainer approval, or a deliberate decision that is explicitly recorded.

### Pitfalls

- **Mode matters.** Debug and release setups diverge on `-O`, `NDEBUG` with its effect on asserts, and occasionally sanitizers. Pin whichever configuration production actually ships: consult the human, hand it over via `--mode` (the value is noted rather than applied, so the database itself must originate from that configuration), and log it in `NOTES.md`.
- **Wrappers.** A build may invoke the compiler through an intermediary such as `ccache clang++` or a script. The pin should list that intermediary as the launcher while pinning the genuine compiler.
- **Multiple entries per file.** When several targets share one file, the database holds multiple entries that potentially diverge. Pin the entry belonging to the target production links, and name the source file explicitly.
- **Headers.** Databases that contain header entries pass them flags inherited from the target that includes them. Always translate a header-defined function via a `.cpp` that includes the header, never in isolation.
- **Platform.** A laptop configuration frequently picks a local toolchain, such as macOS instead of the Linux toolchain production uses. Perform pinning on a host matching the production platform and against its configuration.
- **Drift.** Recreate the pin at every daily rebase. Treat any altered pin as a finding requiring an explanation, just as an altered translation would.

## Compiled languages without a compilation database

Derive the pin from the build instead:

- the compiler identity exactly as the compiler reports itself;
- the language edition or standard version;
- the release-profile flags that affect meaning: optimization level, debug assertions, overflow checks. Release profiles frequently disable overflow checks, so arithmetic wraps;
- the target platform.

Extract these from the build: the build tool's profile and its verbose command lines (e.g. `cargo build -v`), or the resolved arguments of the build system's rule. The frontend's export of the program must run with identical flags.

## Interpreted languages (e.g. Python)

The pin comprises the interpreter together with its precise version and build. Record:

- the self-reported version (`python3 -VV`) alongside the corresponding upstream tag;
- the build commit (`sys._git`), when the build records one; a build from a release tarball records none, leaving its release version as the sole identity. The oracle verifies both on every run, so CI and the production build test the same thing;
- the semantically significant settings: `PYTHONHASHSEED` (pin it), `-O` (assert handling), the recursion limit (the oracle pins it; the interpreter models the same depth), `sys.maxsize` (the target);
- the production mode, verified by the human (interpreted, plus which flags).

Execute the trusted suite from the fetched corpus at the pinned tag, never from the installation's own `Lib/test`: a distribution's build may patch the implementation and its tests, which would cause testing of the distribution's suite rather than the implementers'. Pin the upstream tag corresponding to the build. Enumerate the modules in the fetched tag before proposing a suite selection.
