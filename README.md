# Dynamical Mordell–Lang Conjecture Proved for Almost All Polynomial Maps, in Every Dimension

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/PIGGT.NQVNO  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25563227  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25319864  
**Hexagon:** https://hexagonmath.org/2612.03341  

## Summary

For every dimension `n >= 1` and every degree `d >= 2`, we prove the dynamical Mordell–Lang conjecture for a very general polynomial self-map of complex affine `n`-space: every infinite subset of any single orbit is Zariski dense, with arbitrary starting point and closed subvariety. More generally, whenever the leading forms induce a very general endomorphism at infinity and the polynomial map varies in moduli over the field of those forms, the return times to every closed subvariety form a finite union of arithmetic progressions and a finite set.

## Repository Contents

- `paper/dynamical_mordell_lang_polynomial_maps_v2.pdf` — Frozen `v2` manuscript PDF (13 pages).
- `paper/dynamical_mordell_lang_polynomial_maps_v2.tex` — Standalone public LaTeX source for `v2`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v1`](https://github.com/david44hello/paper_dynamical-mordell-lang-polynomial-maps/tree/v1/lean), Apache License 2.0).
- Earlier release: tag [`v1`](https://github.com/david44hello/paper_dynamical-mordell-lang-polynomial-maps/tree/v1).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_dynamical-mordell-lang-polynomial-maps/tree/v1/lean (checked with `lake comparator` using `nanoda` 0.4.32). 33 of 40 checked statements are proved unconditionally (Theorem A in dimension one and its reductions, root choices and period-connectivity steps in Section 5.2, counting bounds of display 25 given fixed-point counts, and elementary algebraic and orbit steps in Sections 1–5), and 7 (Lemma 4.2 and the local return test along one progression in Section 4.4, together with the multiplier-consequence step of Lemma 2.1, local linearization in Lemma 4.1, the nondense-orbit deduction of Lemma 2.2, and the progression-density and final assembly implications of Section 5.4) are proved from the characteristic-zero Skolem–Mahler–Lech theorem cited from Derksen, 2007, Theorem 1.1 for the first two and, for the other five, unformalized premises established in the paper's own text: multiplier independence from Lemma 2.1, the subvariety dimension bound of Lemma 2.2, orbit density in Section 5.4, and the progression inputs from Theorem B and Lemma 1.1, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorem A in dimension at least two, Theorem B, Lemmas 1.1, 2.1, 2.2, and 3.1, Propositions 3.2, 5.1, and 5.2, Corollary 3.3, and the moduli, coordinate-chart, and monodromy arguments are not formalized as stated.

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 11:37:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
