# Pfaffian testing and signability for matrix pairs are coNP-complete

[Nidhal Mghirbi](https://orcid.org/0009-0005-6534-1118) and [Seth Douglas](https://orcid.org/0009-0007-4708-3252) · [finite.works](https://finite.works)

Version 1.1.0 · 13 December 2026 · [Zenodo archive, programs and Lean sources](https://doi.org/10.5281/zenodo.25136257)

## Read and build

[Theorem A](introduction.tex) treats recognition and signability for rational matrix pairs. [Theorem B](network.tex) gives a sharp sparsity threshold for the principal-minor test on network matrices. The discussion in [Section 8](discussion.tex) separates total search from finding a signing when existence is promised.

Run the following commands from this directory with pdfLaTeX from TeX Live 2025. The section files include the figures and bibliography. The resulting `main.pdf` is distributed as `paper.pdf`.

```sh
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

[main.tex](main.tex) is the entry point for this edition. [abstract.txt](abstract.txt) matches page 1 and [CITATION.cff](CITATION.cff) gives the citation metadata. To verify the release sources, run `sha256sum -c SHA256SUMS` here. The release manifest covers the files in this directory and its subdirectories, excluding itself and generated files.

## Finite computations

With a POSIX shell, `diff`, g++ supporting C++17 and GCC bit intrinsics, and Python 3.10 or later, run

```sh
sh anc/check.sh
```

Expect `matroid_check passed` and `certificates passed`. The script writes to `anc/replay/` and compares both outputs with the supplied transcripts. [Appendix A](reproduction.tex) gives the selection rule for the 1,298 digraphs and the counts for all 159,671,296 transversals. The rational sample compares the signing algorithm with exhaustive search on 600 pairs.

## Lean proofs

[Appendix B](formal.tex) maps the results to the audited declarations. The matrix reductions start with degree-bounded digraphs. The matroid corollary assumes representation uniqueness, and the signing algorithm assumes correct oracles. The preliminary degree reduction, hardness of directed two-linkage, bit costs and complexity classifications are outside the formal development.

On Linux with elan, Python 3.10 or later, Git, curl and zstd, run

```sh
elan toolchain install leanprover/lean4:v4.35.0
LEAN_NUM_THREADS=1 python3 anc/lean/verify.py --cache
```

Omit `--cache` when the exact dependencies are already built. The [Lake manifest](anc/lean/pfaffian/lake-manifest.json) pins Mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679`. The verifier checks [66 library targets](anc/lean/targets.txt) and [the four-base minimum](anc/lean/FourIsSharp.lean). It audits axioms, replays the compiled modules with leanchecker and checks exported declarations with Nanoda. The expected last line is `Passed 67 audit targets.`

### Reading the ancillary files

The [ancillary instructions](anc/README.md), [proof guide](anc/lean/Guide.md) and checksums are preserved with the supplied code. Their compilation example and the manuscript entry in `anc/SHA256SUMS` refer to the single-file manuscript. Use the build instructions and checksum file above for this edition. The commands for the proofs and finite checks are unchanged. To check the ancillary files alone, run `grep '  anc/' anc/SHA256SUMS | sha256sum -c -` from this directory.

| Guide numbering | Paper | Subject |
| --- | --- | --- |
| Theorems 1 and 2 | Theorems A and B | Matrix and network reductions |
| Proposition 3 | Proposition 2.1 | Certificate over any field |
| Lemmas 4 and 5 | Lemmas 4.1 and 4.2 | Signs and linkage |
| Proposition 6 | Proposition 4.3 | Minimum obstruction in this family |
| Corollary 7 | Corollary 4.4 | Matroid representations |
| Corollary 8 | Corollary 6.1 | Opposite pairs at a fixed assignment |
| Proposition 9 | Proposition 7.1 | Oracle search |

## Licenses

The paper, its LaTeX source, figures and reference transcripts use [CC BY 4.0](LICENSE-CC-BY-4.0.txt). The programs, scripts and their documentation use the [MIT License](LICENSE-MIT.txt).
