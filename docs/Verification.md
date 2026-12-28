# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Module inventory](Modules.md) ·
[Clean replay log](verification/verification.log) ·
[Clean build log](verification/build.log) ·
[Palomar static log](verification/registry.log) ·
[Input manifest](verification/sources.sha256)

This document records the clean single-pass `x86_64` Linux formal verification
executed on 2026-12-28 UTC (`06:10:49` to `06:28:19` UTC), together with the
post-packaging integrity checks and `PalomarSubmission` static validation on
this standalone repository.

## Observed timings and resource usage (`x86_64` Linux)

Starting from a clean independent copy containing zero pre-existing project
build artifacts and only the nine pinned public dependencies with their Mathlib
v4.36.0 cache restored, the single-pass verification script
[`VERIFY_JOBS=2 bash scripts/clean.sh`](../scripts/clean.sh) completed in
**1,029 seconds (17 minutes 9 seconds)** for the verification core (**1,050
seconds / 17 minutes 30 seconds** including the 21-second standalone checkout
and dependency copy), with exit status `0`, zero build errors, zero build
warnings, and dual-kernel Lake Comparator acceptance of all 31 comparison
targets. The complete raw logs are preserved verbatim in
[verification.log](verification/verification.log) and
[build.log](verification/build.log).

| Stage | Elapsed time (s) | Largest child max RSS (KiB) | Sampled tree peak RSS (KiB) | Outcome |
| --- | ---: | ---: | ---: | --- |
| Clean build (`Solution` and `Challenge`) | 840.54 | 3,366,860 | 4,412,784 | 19,059 jobs; all 404 build modules built, 0 errors, 0 warnings |
| Static source & metadata audit | 0.36 | 104,736 | 184 | 405 `module` Lean files, 31 matched slots, 0 forbidden primitives |
| Pinned dependency audit | 0.21 | 90,260 | 284 | 9 pinned packages clean; `Challenge` `trust_level: high` |
| Axiom check (`Axioms.lean`) | 2.06 | 3,771,944 | 4,070,036 | 31 `#check` targets and 31 `#print axioms` declarations passed |
| Lake Comparator total (`scripts/compare.sh`) | 185.98 | 1,187,168 | 7,459,116 | Single export compared and replayed on both kernels |
| &nbsp;&nbsp;of which `leanexport` | 34.02 | — | 7,344,532 | Exported `Challenge` and `Solution` closures |
| &nbsp;&nbsp;of which `con-ron --jobs=2 --verified` | 15.01 | — | 567,988 | `con-ron: accepted 68366 declarations (--verified)` |
| &nbsp;&nbsp;of which Lean default kernel (`leanchecker`) | 108.07 | — | 1,034,260 | `Lean default kernel accepts the solution` / `Your solution is okay!` |
| **Total single-pass verification** | **1,028.99** | **3,771,944** | **7,478,824 (~7.13 GiB)** | **Passed (`2026-12-28T06:28:19Z`; 1,050 s with setup)** |

In [`scripts/measure.py`](../scripts/measure.py), `largest_child_maxrss_KiB`
records Linux `getrusage(RUSAGE_CHILDREN)` peak RSS while
`sampled_tree_rss_KiB` sums descendant RSS at ~1-second intervals (individual
kernel rows report single-process peak sampled RSS and first-to-last observation
span). Both replay kernels verified the identical exported `Solution` file
(SHA-256 `28dfe1c563a42ca021c2e607867e7c2ead559cd50cab3f91768fec8e9d651762`).
The total wall time (17.5 min; comparator 3.1 min, `con-ron` 15.01 s) and peak
tree RSS (~7.13 GiB) sit well within Palomar's default
`palomar-namespace-16x32-v1` runner limits (31.4 GiB RAM, 350-minute job
budget, 60-minute initial `con-ron` cap).

## Scope of verification

1. **Independent specification and proof isolation.**
   [`Challenge.lean`](../Challenge.lean) (858 physical lines, 46,513 bytes)
   imports only `Mathlib` and shares its public definition preamble verbatim
   with the eleven specification modules `DirtyBH/Statement.lean` through
   `DirtyBH/Probe.lean`. Each of the 31 public theorems in `Challenge.lean`
   uses a private statement-only postulate `private axiom spec_*`.
   [`Solution.lean`](../Solution.lean) and all 402 imported modules under
   [`DirtyBH/`](../DirtyBH/) never import `Challenge.lean`, contain zero
   `sorry`, `native_decide`, or extra axioms, and prove all 31 targets
   concretely.
2. **Axiom whitelist audit.**
   [`Axioms.lean`](../Axioms.lean) executes `#check` and `#print axioms` on all
   31 comparison targets. Every declaration depends exclusively on `propext`,
   `Classical.choice`, and `Quot.sound` (axiom output SHA-256
   `387c8b123a5c101655dd0e257bf9a171e202e238bf69f797c933235c0d963764`).
3. **Dual-kernel Lake Comparator replay.**
   [`scripts/compare.sh`](../scripts/compare.sh) checks that the committed
   [`comparator.json`](../comparator.json) omits `external_kernels` (as
   required for Palomar submission), verifies the `con-ron` binary SHA-256,
   writes a temporary configuration enabling `con-ron --jobs=2 --verified`, and
   runs `lake comparator` inside Linux `bubblewrap` namespaces
   (`scripts/bwrap-threads.sh` hashes the read-only export before each kernel
   and restores deterministic single-thread and hash-seed variables after
   `--clearenv`). Both `con-ron` (68,366 declarations) and Lean's default kernel
   accepted the identical export.

## Post-verification standalone packaging and fingerprints

After the 2026-12-28 Linux verification run (whose 418-input digest recorded in
[verification.log](verification/verification.log) was
`acc9818adfb8d3271c3396ecd0884916a4dedc660f9bc8a1aa7e7802f7326524`), standalone
packaging updated only English documentation, Palomar v0.4 metadata, and
packaging scripts (`README.md`, `formalization.yaml`, `CITATION.cff`, `docs/`,
`.github/workflows/palomar-preflight.yml`, `scripts/check.py`, plus single-line
provenance comments in `scripts/audit.py` and `scripts/verify.sh`), together
with four single-line theorem docstrings in `Challenge.lean` and `Solution.lean`
replacing internal draft shorthand with self-contained descriptions. **Every non-comment Lean
token across all 405 `.lean` files is byte-for-byte identical to the
VM-verified build**, enforced by the comment-stripped digest checked in
[`scripts/check.py`](../scripts/check.py). All 402 modules under `DirtyBH/` and
`Axioms.lean` are completely untouched byte-for-byte.

| Item | Checked value |
| --- | --- |
| Verification host (VM run) | `x86_64` Linux, Bash, Python `3.12.3`, `bubblewrap 0.12.0` |
| Lean | `4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Lake | `5.0.0-src+611c117` |
| Mathlib | `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (9 pinned packages) |
| `con-ron` (Linux VM run) | `v4.37.0-rc2`, SHA-256 `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de` |
| Solution export SHA-256 (both kernels) | `28dfe1c563a42ca021c2e607867e7c2ead559cd50cab3f91768fec8e9d651762` |
| `LICENSE` SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` (verbatim Apache-2.0) |
| VM pre-packaging inputs (418 files) | `acc9818adfb8d3271c3396ecd0884916a4dedc660f9bc8a1aa7e7802f7326524` |
| Pre-packaging raw Lean SHA-256 (405 files) | `41e4a267284e7212b5c38e4d8af1e7edafa2df20da296b2bd4377fb73a18de5f` |
| **Non-comment Lean SHA-256 (405 files, invariant)** | `9bc8282e04a3219a0a4aa284f4532a6ce88ae9a13eb9c463f859c48b11a5fd15` |
| Current Lean SHA-256 (405 files) | `1a03e44724f43ca189ec695143927b171f613207b41db929571fb85f109fd5f6` |
| Current Inputs SHA-256 (421 files) | `3c12a8828d8f12aba3f6e4c74602c42c533912d6a7babcbb101c95f8ce5f5b9c` |
| Lean source inventory | 405 `module` files, 36,664 physical lines; longest `Challenge.lean` (858 lines, 46,513 bytes) |
| Standalone checkout size | `430` files, `1,779,964` bytes (~1.70 MiB; limit 500 MiB) |

## `PalomarSubmission` static checks

Against a clean checkout of
[`PalomarRegistry/PalomarSubmission`](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8)
at commit `e6254aed82dfc3bace3b4a7109c2c29a1cca56e8`, we ran
`load_formalization_metadata`, `normalized_provenance`, live ORCID record
validation (`0009-0002-7439-7066` -> `Kou Misaki`), `load_comparator_config`,
`repository_license_file`, `supported_toolchain`, `manifest_packages`, and
`inspect_lean_sources`. As recorded in
[registry.log](verification/registry.log), all static checks passed (`v0.4`,
`original`, `substantive-development`, 31 targets, 3 standard axioms, no
`external_kernels`, verbatim Apache-2.0 `LICENSE`, 9 pinned packages, 405
`module` Lean files, `Challenge.lean` at 858 lines / 46,513 bytes with sole
import `Mathlib`, `errors=[]`).

## Reproducing from a fresh checkout

Offline manifest, metadata, and invariant non-comment Lean digest checks (no
Lean installation required):

```sh
python3 -B scripts/check.py --manifest
```

Full Linux single-pass build, audit, and dual-kernel comparator replay (with
`elan`, Lean 4.36.0, `/opt/palomar/bin/con-ron`, `/opt/palomar/bin/bwrap`, and
`PalomarSubmission` installed):

```sh
set -euo pipefail
export PATH="$HOME/.elan/bin:/opt/palomar/bin:$PATH"
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 GIT_OPTIONAL_LOCKS=0
unset LEAN_PATH LEAN_SRC_PATH
mkdir -p .lake
export TMPDIR="$PWD/.lake"
lake exe cache get
VERIFY_JOBS=2 bash scripts/clean.sh
```

On GitHub Actions,
[`.github/workflows/palomar-preflight.yml`](../.github/workflows/palomar-preflight.yml)
invokes the official `PalomarRegistry/PalomarSubmission` workflow pinned at
`e6254aed82dfc3bace3b4a7109c2c29a1cca56e8` on `palomar-standard-v1` (requiring
the repository to be public).

## Limitations of local verification

The timings and peak memory above were observed on a dedicated `x86_64` Linux
verification host rather than Palomar's hosted CI runner. Hosted GitHub Actions
execution, advisory `nanoda` replay, Palomar Registry acceptance, and
independent peer review lie outside this local verification record.
