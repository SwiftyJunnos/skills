# PTX

A first slice of NVIDIA's PTX for `sm_103a`: data-parallel elementwise kernels. Each
thread reads 16-byte vectors of bf16 (and scalar 16/32/64-bit words) from global memory
at computed offsets, computes in `f32` and 32/64-bit integers, and writes 16-byte vectors
back with round-to-nearest or stochastic-rounding bf16 conversions, in a grid-stride
loop, with no shared memory, no barrier and no atomic. The semantics is bit-exact:
registers hold 32/64-bit words and floating-point instructions are IEEE binary32/bf16
operations on their bit patterns (FloatLib). Everything outside the slice is a frontend rejection with a reason
(fail-closed).

## The parts

| Part | Is |
|---|---|
| `oracle.toml` | the pin: PTX ISA 8.8 for `sm_103a`, assembled by nvJitLink 13.3 (`nvidia-nvjitlink==13.3.33`, by sha256), run on a GB300 (compute capability 10.3) through the CUDA driver API |
| `Semantics/` | `Value` (words, IEEE decoding, the unspecified NaN), `Syntax` (operands, instructions, programs), `Interp` (the executable interpreter: one thread's steps, and a launch of a grid of threads) |
| `Tests/` | `Interp.lean` (65 `#guard`s over instructions and launches), `Rules.lean` (single rules the other tests reach only together: contraction, `selp`, NaN comparisons, alignment), `Scalar.lean` (32-bit integer forms, packing, scalar loads and stores) and `Rounding.lean` (`abs.f32`, `setp.nan`, `cvt.rn.bf16`, stochastic rounding) |
| `Frontend/ptx2lhl.py` | PTX text → Lean syntax, fail-closed; `FEATURES.md` classifies every directive, declaration and instruction form (51 rows of interpreted forms, 6 checked-and-dropped module forms; everything else rejected) |
| `Conformance/handwritten/` | 18 programs with `// lhl-launch/-buf/-param/-ex2` headers (`oracle/spec.py`): their launch, buffers and which words are floating-point |
| `Conformance/reject/` | 44 near misses with `// expect-reject: <reason>` |
| `Conformance/oracle/` | `oracle.py` (runs the programs on a GPU with `ctypes` on `libcuda`, and measures the GPU's `ex2.approx` on the inputs they use), `spec.py` (the header format), `gpu-run.sh` (the whole GPU run, below) |
| `Conformance/difftest.py` | runs each program in the interpreter with the GPU's `ex2` table and compares it with recorded GPU results |
| `Conformance/features_test.py` | every rejection is for its reason; the classification matches the frontend |
| `Conformance/mutants.py`, `mutate.py` | 101 mutants of the interpreter and the frontend; each must be killed |
| `Conformance/results/` | recorded GPU results and their difftest reports (below) |
| `tools/Harness/Ptx.lean` | `runSpec`: runs a launch and renders the outcome as `oracle.py` does |

## Modelling decisions

- **Launch.** A grid of `grid × block` threads (`x` only) over global memory made of
  disjoint allocations. With no shared memory, barrier or atomic in the slice, threads
  run one after another, each to completion; the launch is `ub` if one thread writes a
  byte that another reads or writes (the conflict check), because the order would then
  be observable. So for programs in the slice, a defined outcome holds for every
  interleaving. Outcomes: the memory after the launch, `ub`, `stuck` (outside the slice),
  `outOfFuel`, or `launch` (the driver refuses: a block other than `.reqntid`).
- **Contraction.** `add`/`sub`/`mul.f32` without a rounding modifier may be fused by the
  code generator (the PTX ISA, "add", "mul"). A product remembers its operands, and an
  unmodified `add`/`sub` using it may take the fused, singly rounded result instead: a
  choice read from an oracle `Nat → Nat`, so theorems quantify over every choice.
  `.rn` forms never fuse.
- **`ex2.approx.ftz.f32`** is specified only to 2 ulp: it is a parameter
  `ex2 : UInt32 → UInt32`. Proofs assume what they need of it (e.g. the documented
  bound); the oracle measures a GPU's and the difftest runs with that table.
- **NaN results are unspecified** ("Single-precision instructions return an unspecified
  NaN"): a parameter `nan : String → List UInt32 → UInt32` (the NaN an instruction
  returns on given operand bits; any non-NaN value stands for the canonical NaN). Proofs
  hold for every choice; the difftest compares declared floating-point words up to
  NaN-ness.
- **Undefined behaviour** that the slice can reach (misaligned or out-of-allocation
  vector accesses, conflicting threads) is the outcome `ub`. Duplicate registers in a
  destination vector (undefined in the ISA) are rejected by the frontend.

## Gates

`ci/check.sh Ptx` runs what needs no GPU: `lake build PtxTests`, `features_test.py`, and
`difftest.py` without results (every handwritten program translates and runs in the
interpreter); `--full` adds `mutate.py`. **CI never runs anything on a GPU.**

## Running on a GPU

From the repository root, on a machine with an NVIDIA GPU or with ssh access to one:

```bash
Languages/Ptx/Conformance/oracle/gpu-run.sh                  # this machine's GPU 0
Languages/Ptx/Conformance/oracle/gpu-run.sh --host HOST      # HOST's GPU 0, over ssh
Languages/Ptx/Conformance/oracle/gpu-run.sh --host HOST NAME # results/NAME.json
```

The GPU side needs only the NVIDIA driver and `python3` (standard library): the script
copies `oracle.py`, `spec.py` and the handwritten programs to a fresh directory, runs
them with `oracle.toml`'s environment, and removes the directory. Locally it writes
`Conformance/results/<NAME>.json` (default `<target>-<UTC date>`), adds the checkout's
revision, runs `difftest.py --results` on it, and writes the report next to it as
`<NAME>.difftest.txt`. The exit status is the difftest's: 0 only if every program
agrees or cannot be assembled on that GPU. `--oracle-only` skips the difftest (a GPU
host without Lean); run `difftest.py --results FILE` later.

Each recorded case carries the sha256 of the program it ran; a program changed since
then is `STALE` (and fails) until it is run again. Commit the results file and its report
with the change they are evidence for. A divergence goes to `DIVERGENCES.md`.

Verdicts: `AGREE`; `DIVERGE` (with both outcomes); `ASM-FAIL` (the GPU cannot load the
program, e.g. `setp.gt.bf16` needs `sm_90`; not run, no evidence either way);
`NO-RESULT`; `STALE`.

## Evidence status

**No run on the pinned oracle yet.** Two gaps stand between a GPU run and pinned
evidence:

1. no run on the pinned GPU (a GB300) yet;
2. `oracle.py` assembles with the driver's JIT, not the pinned nvJitLink, and the
   frontend does not yet check the nvJitLink sha256 that `oracle.toml` names. So every
   result file says `"pinned_oracle": false`, even on a GB300 (`device_is_pin` records
   whether the device matched).

On any other GPU, `oracle.py` rewrites `.target sm_103a` to the device's architecture
and the run is a **pre-check**: agreement there is not agreement with the pin.

Recorded runs (`Conformance/results/`):

| Run | Device | Result |
|---|---|---|
| `sm_80-a100` | an A100 (`sm_80`, driver 13.0), pre-check | 16 programs `AGREE`; 2 `ASM-FAIL`, as expected: `bf16_setp.ptx` (`setp.bf16` needs `sm_90`) and `cvt_rs.ptx` (`.rs` needs `sm_100a`); `exp_pipeline.ptx` ran with that GPU's measured `ex2` |

So every construct of the slice except `setp.gt.bf16` and `cvt.rs.satfinite.bf16x2.f32`
agrees with an A100 on the conformance programs. That is not agreement with the pin:
the target differs (`sm_80` for `sm_103a`) and so does the assembler. `cvt.rs` can only run on the pin.

## Comparison with *Formalizing PTX in Lean to Prove GPU Kernel Correctness*

Koska, Koska and Koska (SF Tensor), arXiv:2611.04447, 2026
(<https://arxiv.org/pdf/2611.04447>), formalize PTX in Lean to prove functional
correctness of hand-written kernels (a WGMMA GEMM, FlashAttention, a three-kernel MoE
pipeline, a megakernel with an atomic work counter). The two models make different
choices on almost every axis; they are complementary rather than competing.

| | That paper | This slice |
|---|---|---|
| Goal | functional correctness ("semantic, not numerical") | bit-exact results, so numerical error bounds can be proved |
| Floats | exact reals (`fma(a,b,c) = a·b+c`, `ex2(x) = exp(ln 2·x)`); no rounding, no bit reinterpretation | IEEE binary32/bf16 bit patterns (FloatLib), every rounding modelled; integer operations on float bits (e.g. building `2^n` with `shl.b32`) work |
| Unspecified results | n/a (reals) | `ex2.approx` and NaN results are parameters; contraction is a choice |
| Concurrency | the full axiomatic PTX memory model (Lustig et al., plus proxies): per-thread oracle for loaded values, consistency axioms (coherence, atomicity, SC-per-location, causality; no-thin-air and Fence-SC omitted, which admits more executions) | none needed: no shared memory, barriers or atomics; threads run in turn and a write/read conflict between threads is `ub`, so defined outcomes are interleaving-independent |
| Constructs | 81 instruction forms: scalar, control flow, memory, `bar`, `mbarrier`, `cp.async`, TMA, `mma.sync`, `wgmma`, atomics, shuffles; multi-kernel pipelines | about 60 forms: 32/64-bit integer, `f32` arithmetic with `.rn`/`.rm`, `rcp.rn`, `ex2.approx.ftz`, `cvt.sat`, bf16 conversions including stochastic rounding (`cvt.rs.satfinite`), compare and select, scalar and `v4` global loads and stores, branches, special registers, `.reqntid` |
| Input | hand-written PTX (they note compiler output is harder) | PTX as NVVM emits it, mechanically translated; the frontend rejects anything outside the slice |
| Soundness stance | over-approximate where the ISA is ambiguous | parameters for what the ISA leaves open, `ub` for undefined behaviour, rejection for anything unmodelled |
| Undefined behaviour | assumed absent (not proved) | `ub` is an outcome; a theorem about a defined outcome rules it out for that launch |
| Termination | partial correctness | fuel; a proved outcome is reached within the fuel |
| Validation of the model | kernels tested against a reference on H100/B200; non-vacuity theorems | differential testing of each construct against a GPU (`Conformance/`, pending the pin), rejection programs, mutation testing |
| ISA / Lean | PTX ISA 9.4, Lean 4.35 | PTX ISA 8.8 (`sm_103a`), Lean 4.35 |
| Size | 2 629 lines of definitions; 34 034 proof lines for 454 instructions | about 800 lines of semantics (`Semantics/`) |

What each could take from the other: their memory model is what this slice will need
once a kernel uses shared memory, barriers or asynchronous copies. Their limitations
section lists bit-level reinterpretation of floats and numerical error among its gaps,
and those are what this slice is built for. Their non-vacuity theorems guard against an
over-constrained model; here the interpreter is executable and each construct is
compared with a GPU instead. The paper links no repository, so the comparison is with
the paper's text only.
