# Lean proofs: the dynamical Mordell–Lang conjecture for very general polynomial maps, selected steps

See the [repository overview](../README.md).

This folder proves in Lean 4 selected results and steps of the paper, stated with Lean's mathematical library: Theorem A in dimension one and the reductions between its forms, Lemma 4.1, Lemma 4.2, the deduction of the second claim of Lemma 2.2 from its first, the final assembly step of the proof of Theorem B, the last steps of the proof of Theorem A, the move combinatorics of Proposition 5.1, the order of forms behind the boundary claim of §3.2 and formula (14), the valuation estimates of Lemma 2.1 and formula (7), the fact about tail closures in Lemma 2.2, the root-of-unity arithmetic of Section 5.2, and the counting inequalities of Proposition 5.2. Every theorem is proved from Lean's three standard axioms, with its hypotheses stated in full; Lemma 4.2 and the test along one progression in §4.4 take Lech's theorem (the Skolem–Mahler–Lech theorem in characteristic zero) as one of their hypotheses. Theorem A in dimension at least two and Theorem B are not proved here.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 40 distinct declarations across 31 mapped rows (19 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
