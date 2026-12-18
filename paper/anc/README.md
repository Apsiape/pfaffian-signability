# Pfaffian testing and signability for matrix pairs are coNP-complete

Nidhal Mghirbi and Seth Douglas

This package contains the [complete LaTeX manuscript](../Pfaffian-Signability.tex), Lean proofs, verification records and separate finite checks. All commands below assume the directory containing the manuscript. Extract the archive before running them.

**Scope.** The machine-checked reduction starts with degree-bounded instances. The Webb corollary assumes representation uniqueness. The paper supplies that proof, the degree reduction and the complexity analysis. Read the [proof guide and declaration index](lean/Guide.md) for the precise correspondence. The main library contains 66 audit targets. The last target combines the upper and lower bounds for the least obstruction.

## 1. Reproduce the machine checks

Use a Linux environment with Python 3.10 or newer, Git, curl, zstd and the official Lean 4.35.0 toolchain. With [elan](https://github.com/leanprover/elan) on the path, run

```sh
elan toolchain install leanprover/lean4:v4.35.0
python3 anc/lean/verify.py --cache
```

The first run needs network access for the pinned dependencies and Mathlib cache. The distribution contains source files only for the formalization. It omits toolchain binaries, downloaded dependencies, local build directories and compiled proofs. The Mathlib revision in each Lake manifest is `56a005855ea17e0b0958f73ec801ae140b0a1679`. Keep the manifests unchanged. When dependencies and their compiled files are already present, omit `--cache`. To reduce peak build memory, set `LEAN_NUM_THREADS=1` before the command. The default in the verifier is two threads.

A successful run ends with `Passed 67 audit targets.` The [recorded run](lean/verification.txt) is a comparison point. The script rebuilds the proofs and does not consume this record.

1. Lake compiles each project with the pinned toolchain. The verifier compares the names and axiom reports from Lean with [targets.txt](lean/targets.txt) and the extra declarations listed in [verify.py](lean/verify.py).
2. `leanchecker` replays the project modules. The verifier checks the set of replayed modules.
3. `leanexport` sends each group of named declarations with its dependencies to the independent Nanoda kernel checker. Both processes must succeed. The [policy](lean/nanoda.json) permits only `propext`, `Classical.choice` and `Quot.sound`. Overlapping dependencies are counted in each group.

This checks the stated Lean propositions. A hypothesis quantified in a theorem remains a hypothesis even when its axiom report passes.

## 2. Reproduce the finite computations

Use a POSIX shell, diff and Python 3.10 or newer. All Python files use the standard library. A C++17 compiler accessible as g++ is required for the graph checks.

```sh
sh anc/check.sh
```

The script compiles `matroid_check.cpp` with g++ in C++17 mode. It checks the selected trees and four-basis witnesses on 1,298 normalized graphs with four to six vertices. It also runs `certificates.py`, comparing the oracle procedure with exhaustive signing on 600 rational pairs.

Each run writes into `anc/replay/` and compares the output with the supplied text files. These finite checks are independent of the proof verifier.

## 3. Compile the paper

Use a current TeX Live distribution with AMS classes, Latin Modern, microtype, TikZ, booktabs, geometry and hyperref. All figures and references are in the single source file. No external images, bibliography processor or shell escape are needed.

```sh
for pass in 1 2 3
do
  pdflatex -interaction=nonstopmode -halt-on-error Pfaffian-Signability.tex || exit 1
done
```

To check the distributed files on Linux, run `sha256sum -c anc/SHA256SUMS` from the same directory. The manifest covers the manuscript, source files, documentation and records in the source archive. It excludes its own checksum and all regenerated files.
