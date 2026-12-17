# Dynamical Mordell–Lang Conjecture Proved for Almost All Polynomial Maps, in Every Dimension

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)  
**Zenodo Concept DOI:** [10.5281/zenodo.25319864](https://doi.org/10.5281/zenodo.25319864)

This repository contains the frozen manuscript (`v1`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Dynamical Mordell–Lang Conjecture Proved for Almost All Polynomial Maps, in Every Dimension*.

## Summary

For every dimension `n >= 1` and every degree `d >= 2`, we prove the dynamical Mordell–Lang conjecture for a very general polynomial self-map of complex affine `n`-space: every infinite subset of any single orbit is Zariski dense, with arbitrary starting point and closed subvariety. More generally, whenever the leading forms induce a very general endomorphism at infinity and the polynomial map varies in moduli over the field of those forms, the return times to every closed subvariety form a finite union of arithmetic progressions and a finite set.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/dynamical_mordell_lang_polynomial_maps_v1.pdf` | Frozen `v1` manuscript PDF (13 pages) |
| `paper/dynamical_mordell_lang_polynomial_maps.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`DMLPoly`, `38` unconditional `PROVED` + `2` conditional `PROVED GIVEN` = `40` mapped declarations across `23` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`38` unconditional `PROVED` + `2` conditional `PROVED GIVEN` = `40` mapped declarations, `0` custom axioms; Theorem A proved in dimension one and stated in higher dimensions; Theorem B kept in paper):** Selected steps of the proofs are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) and checked with `lake comparator` using `nanoda 0.4.32`, including Theorem A in dimension one and its reductions, Lemma 4.1, Lemma 4.2 and the test along one progression in Section 4.4 (assuming the Skolem–Mahler–Lech theorem `[D, Theorem 1.1]`), the root choices of Section 5.2, and the counting bounds in (25) given fixed-point counts. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
