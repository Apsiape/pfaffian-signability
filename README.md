# Pfaffian testing and signability for matrix pairs are coNP-complete

Nidhal Mghirbi and Seth Douglas. Version 1.1.1 (2026-12-13). [All versions on Zenodo (DOI 10.5281/zenodo.25136257)](https://doi.org/10.5281/zenodo.25136257).

**This is a preprint. It has not been peer reviewed.**

## Abstract

When do the common bases of two rational matrices contribute the same nonzero determinant product, and can column signs enforce this condition? We prove that both decisions are coNP-complete. Hardness already holds for a graph incidence matrix paired with two copies of the identity. The key is a tree with two branches. Interchanging their destinations reverses the sign and encodes two disjoint directed paths. For every nonsignable pair in our construction, four trees certify that no signing works. The same construction shows that testing nonnegativity of all principal minors is coNP-complete for network matrices with unit diagonal and at most three nonzeros per column. With at most two, every such matrix passes. The complexity of finding a signing under a promise of existence remains a separate question.

## Contents

- `CHANGES-1.1.1.md`: the changes in this version.
- `paper/`: the LaTeX source and, in `paper/anc/`, the programs it describes.
- `paper/anc/lean/pfaffian/`: the Lean 4 project. From that folder run `lake exe cache get` and then `lake build`. `paper/README.md` describes the full audit (`paper/anc/lean/verify.py`).
- `pfaffian-signability.pdf`: the paper.
- `README.txt`: the archive's own description, with build and run instructions.

## Licensing

Text and figures: CC BY 4.0. Programs in paper/anc/: MIT License. Licence texts: `LICENSE-CC-BY-4.0.txt`, `LICENSE-MIT.txt`.

## Citation

Please cite the paper through its Zenodo record, [doi:10.5281/zenodo.25136257](https://doi.org/10.5281/zenodo.25136257). `CITATION.cff` gives the same in machine-readable form.
