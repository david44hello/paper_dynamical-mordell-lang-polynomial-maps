# What to read

This folder proves in Lean 4 selected results and steps of the paper, stated with Lean's mathematical library (Mathlib). The two main theorems are not proved here. Theorem A is stated, as the propositions `ThmA`, `ThmAAlgIndep` and `ThmADML` in [DMLPoly/Defs.lean](DMLPoly/Defs.lean), and is proved in dimension one, together with the reductions between its three forms and the last step of its proof in Section 5.4. Its proof in dimension at least two uses Theorem B, Lemma 1.1 and Propositions 5.1 and 5.2, which are not proved here. Theorem B and Lemma 1.1 are not formalized: their hypothesis is stated on the moduli space of endomorphisms of projective space, and Lean's library has no such moduli space. Propositions 5.1 and 5.2 are not proved yet: they use finite étale covers of parameter spaces and their monodromy, density of periodic points of polarized endomorphisms, and Bézout's theorem. Lemma 4.2, the step that tests an equation along the orbit near infinity, and the final assembly of the proof of Theorem B are proved.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv): the Lean theorem for each formalized claim or step, or what is outside the formalization. The definitions are in [DMLPoly/Defs.lean](DMLPoly/Defs.lean) and the statements in [DMLPoly/Paper/Statements.lean](DMLPoly/Paper/Statements.lean).

## Taken as given

One result from the literature is used, as an explicit hypothesis of the two theorems that need it, never as an axiom:

- Lech's theorem, the Skolem–Mahler–Lech theorem in characteristic zero: for a field `K` of characteristic zero and a sequence `a` with `a(n + d) = γ_{d−1} a(n + d − 1) + ⋯ + γ_0 a(n)` for all `n`, the set of `n` with `a(n) = 0` is the union of a finite set and finitely many infinite arithmetic progressions. Source: H. Derksen, A Skolem–Mahler–Lech theorem in positive characteristic and finite automata, Invent. Math. 168 (2007), 175–224, Theorem 1.1 on p. 176. In Lean: `SkolemMahlerLech k` in [DMLPoly/Defs.lean](DMLPoly/Defs.lean), a hypothesis of `lemma_4_2` and `sec4_4_local_return`.

Every other theorem is proved from Lean's three standard axioms with the hypotheses printed in its statement.

## Proved

Each summary inherits every hypothesis of its Lean theorem; the statements in [DMLPoly/Paper/Statements.lean](DMLPoly/Paper/Statements.lean) are the exact claims. A polynomial map of affine `n`-space is an `n`-tuple of polynomials in `n` variables; closed subvarieties are zero sets of families of polynomials; a set is Zariski dense when only the zero polynomial vanishes on it.

§1, orbits and return sets:

- `sec1_iterates_distinct`: the iterates of a point with infinite orbit are pairwise distinct (any self-map of any set).
- `sec1_finite_orbit`: for a point with finite orbit, the return set to any set is a finite set together with finitely many progressions `a + bℕ`, `b > 0`.
- `thmA_in_particular` (Theorem A, "In particular"): if every infinite subset of the orbit of `x` is Zariski dense, the return set of `x` to every closed subvariety is a finite set together with finitely many progressions (any polynomial map over any commutative ring).
- `sec1_dim_one`, `sec1_dim_one_DML`: for every polynomial map of the complex affine line and every starting point, every infinite subset of the orbit is Zariski dense, and the return sets to closed subsets are finite sets together with finitely many progressions.

§1, Theorem A, its forms and dimension one:

- `sec1_exceptional_set`: the coefficient vectors that are not algebraically independent over `ℚ` are exactly the union of the zero sets of countably many nonzero polynomials with rational coefficients, each a proper closed subset.
- `thmA_of_alg_indep`: Theorem A for given `n ≥ 1`, `d ≥ 2` follows from its form for algebraically independent coefficients; off the exceptional set the map has degree exactly `d`.
- `thmA_DML_of_thmA`: Theorem A implies its "In particular" for very general maps, every starting point and every closed target.
- `thmA_dim_one`: Theorem A and its "In particular" hold in dimension one, for every `d ≥ 2`.

§1.1, variation with the top part fixed:

- `sec1_1_invariant_line`: for `n ≥ 2`, `F` homogeneous of degree `d` with `F(v) = v ≠ 0` and `t` transcendental over `ℚ`, the orbit of `v` under `F(Y) + tY` is infinite and lies in the zero set of a nonzero polynomial.
- `sec1_1_powering_fixed_count`: coordinatewise powering `[y] ↦ [y^d]` on `ℙ^{n−1}` over `ℂ` has exactly `(d^n − 1)/(d − 1)` fixed points.

§2, dynamics at infinity:

- `lemma_2_1_consequences` (Lemma 2.1, its consequences): if `λ_1, …, λ_m` are nonzero and multiplicatively independent, no nontrivial Laurent monomial in them is a root of unity, and `λ_i^e ≠ λ_j^e` for `i ≠ j` and `e > 0`.
- `lemma_2_1_primitive_root_period`: a primitive root of unity of order `d^a − 1` has exact period `a` under `z ↦ z^d`.
- `lemma_2_1_zero_not_periodic`: for `c` transcendental over `ℚ`, `0` is not periodic for `z ↦ z^d + c`.
- `lemma_2_1_cycle_abs`: for a nonarchimedean absolute value with `|c| > 1`, every point `z` with `P_c^b(z) = z`, `b ≥ 1`, has `|z|^d = |c|`.
- `eq_7` (7): if also `|d| = 1`, the multiplier `∏_{j<b} d (P_c^j z)^{d−1}` satisfies `|λ|^d = |c|^{b(d−1)}`.
- `lemma_2_2_tail_closures` (Lemma 2.2, the fact about tail closures): for a continuous closed self-map of a Noetherian space the closures of the orbit tails stabilize, the stabilized set maps onto itself, and its irreducible components are permuted.

- `lemma_2_2_nondense` (Lemma 2.2, second claim, from its first claim): for a continuous closed self-map of a Noetherian `T1` space in which every proper irreducible closed subset mapped onto itself by a positive iterate has dimension at most one, the return set of a point with non-dense orbit to every closed set is a finite set together with finitely many progressions. The dimension bound is the first claim of Lemma 2.2, taken here as a hypothesis; it is not proved.

§4, the orbit near infinity:

- `sec3_2_order_of_forms` (§3.2 boundary claim, §4.1): if forms `F_1, …, F_n` of degree `d` over `k` have no common zero in `k^n` other than `0`, then for every nonzero `y ∈ k[[π]]^n` the least order of the `F_i(y)` is `d` times the least order of the `y_i`.
- `eq_14` (14): in the integral presentation (13), if `Y` has a unit entry and `0 ≠ U ∈ πR`, the first `n` entries of the image reduce to `F(Y mod π)`, one of them is a unit, and the order of `π^{N(d−1)} U^d` is `d · ord U + N(d − 1)`.
- `eq_18_growth` ((14) and (18)): if `V(j + 1) = d V(j) + N(d − 1)`, then `V(bj) ≥ (d^b)^j V(0)`.
- `lemma_4_1` (Lemma 4.1): over `R = k[[π]]`, let `S` have normal component of order at least two and tangential components `λ_i z_i` plus terms of order at least two, with `λ_1, …, λ_m` nonzero and multiplicatively independent. Then there are a change of coordinates `(u, w)` over `R`, tangent to the identity, and its formal inverse over `R`, with `w_i ∘ S = λ_i w_i`; on `(πR)^{m+1}` the two maps are inverse bijections and the identity holds pointwise.
- `lemma_4_2` (Lemma 4.2), given Lech's theorem: let `R = k[[π]]` with `k` of characteristic zero, `λ_1, …, λ_m` nonzero and multiplicatively independent, `w_0 ∈ (πR)^m`, `w_j = diag(λ)^j w_0`, and `0 ≠ u_j ∈ πR` with `v(u_j) ≥ D^j v(u_0)` for some `D ≥ 2`. Then every power series `Q ∈ R[[w, u]]` vanishes at `(w_j, u_j)` either for every `j` or for only finitely many `j`.
- `sec4_4_local_return` (§4.4, the test along one progression), given Lech's theorem: let the return map `S` over `R = k[[π]]` have normal component divisible by `u^D`, `D ≥ 2`, and tangential components `λ_i z_i` plus terms of order at least two, with `λ_i` nonzero and multiplicatively independent. For an orbit `x_{j+1} = S(x_j)` in `(πR)^{m+1}` whose normal coordinates are nonzero, every power series `Q` vanishes at `x_j` for every `j` or for only finitely many `j`.
- `sec4_4_assembly` (§4.4): if, after finitely many initial times, on each progression of step `b > 0` membership in a set `N ⊆ ℕ` is the simultaneous truth of finitely many tests, each true at every time of the progression or at only finitely many, then `N` is a finite set together with finitely many progressions.

§5, affine periodic points and strong density:

- `sec5_1_power_fixed_points` (proof of Proposition 5.1): the `r`-th iterate of `o(x) = (x_1^d, …, x_n^d)` has exactly `d^{nr}` fixed points in `ℂ^n`, each simple.
- `sec5_2_tuple_connectivity` (Proposition 5.1, its moves): for `n ≥ 1`, the coordinate moves and the ratio moves connect every tuple of exact period `b` under coordinatewise powering to every other, and to no other tuple.
- `sec5_2_period_order`: a nonzero point of period `a` under `z ↦ z^d` has order dividing `d^a − 1`.
- `eq_24` (24): for `a ≥ 2`, `(d^a − 1)/2 ≤ M_a^*`, `(d^a − 1)/2 > d^{a−1} − 1`, and `M_a^*` divides `d^a − 1`.
- `sec5_2_Mstar_dvd_iff`: `M_a^*` divides `d^r − 1` exactly when `a` divides `r`.
- `sec5_2_Mstar_period`: a root of unity of order divisible by `M_a^*` that is periodic with period `r` under powering has `a ∣ r`.
- `sec5_2_choice_of_roots` ("Choice of roots"): in `ℂ`, given `η` of order `L` and `M ≥ 1`, some `ζ` of order `M` has `ζ/η` of order `lcm(M, L)` or half of it, with the factor two lost only when `M` and `L` have equal positive `2`-adic valuations.
- `sec5_2_ratio_period`, `sec5_2_ratio_period_general`: with `η` of order `d^{a'} − 1` one can choose `ζ` of order `d^a − 1` so that `ζ/η` has exact period `lcm(a, a')` under powering; if the order of `η` divides `d^s − 1`, one can choose `ζ` of order `d^s − 1` so that `ζ/η` has exact period `s`. Not every such `ζ` works: for `d = 3`, `a = a' = 2` and `ζ = η` the ratio is `1`.
- `sec5_2_small_cases`: the cases `d = 2` and `d = 3` discussed after (24).
- `eq_25_first` (25), its first inequality as counting: for any self-map, if `g^r` has exactly `c_r` fixed points for each divisor `r` of `b`, at least `c_b − ∑_{r ∣ b, r < b} c_r` points have exact period `b`.
- `eq_25` (25), its second inequality: `∑_{r ∣ b, r < b} d^{nr} ≤ b d^{nb/2}`.
- `sec5_3_count_exceeds`: for `n ≥ 2` and any `Δ`, `d^{nb} − b d^{nb/2} > Δ d^b` for all large `b`.
- `sec5_4_dense_progressions` (§5.4, first paragraph): if the orbit of `x` is Zariski dense, every subsequence `f^{a+bk}(x)`, `b > 0`, is Zariski dense.
- `sec5_4_final_step` (§5.4, second paragraph): if the return sets of `x` to all closed subsets are finite sets together with finitely many progressions, and every subsequence `f^{a+bk}(x)`, `b > 0`, of the orbit is Zariski dense, then every infinite subset of the orbit is Zariski dense.

## Not proved in Lean

Not formalized (no moduli space of endomorphisms of projective space in Lean's library): Theorem B, Lemma 1.1, Proposition 3.2, Corollary 3.3, and the definitions of a generic leading map and of the moduli space. Not proved yet: Theorem A for `n ≥ 2`, the main claim of Lemma 2.1, the first claim of Lemma 2.2 (its second claim is proved from it), Lemma 3.1, the presentation (13), the wandering case of §4.1, the charts of §4.2, Propositions 5.1 and 5.2 beyond the rows above, and the density of every infinite orbit in §5.4. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) gives the reason for each.

## Where a Lean proof takes another route

- `lemma_4_2`: the paper first sets to zero the coordinates with `w_{0,i} = 0` and proves the valuation formula (21). The Lean proof takes the least normal degree `a` whose layer has a nonzero monomial amplitude, fixes one coefficient `s` witnessing it, shows with Lech's theorem and a Vandermonde system that this coefficient of the layer is eventually nonzero, and concludes that `Q(w_j, u_j) ≠ 0` for large `j` by comparing coefficients near `π^{a v(u_j) + s}`; (21) is not stated separately.
- `sec1_1_powering_fixed_count`: the paper normalizes the first nonzero entry of a fixed point to one. The Lean proof counts the `d^n − 1` nonzero fixed vectors of `y ↦ y^d` and divides by the `d − 1` representatives of each fixed projective point.
- `sec5_4_dense_progressions`: the paper uses finiteness of the map to see that forward images of a proper closed set are proper. The Lean proof needs only density of the orbit: if `p` vanishes on the progression, the product of `p ∘ f^s`, `1 ≤ s ≤ b`, vanishes on a tail of the orbit, so one factor is zero, and then `p` vanishes on a tail, which is dense.
- `sec5_2_choice_of_roots`: the paper chooses `ζ` prime by prime. The Lean proof combines a primitive root and its inverse over coprime factors by the Chinese remainder theorem, which keeps the order of the numerator and the prescribed denominator.

## How the release was checked

The verification command passed from a clean build of the project with Lean and Mathlib 4.35.0. Independent `#print axioms` checks for all 40 declarations agreed with [AUDIT.md](AUDIT.md). Each used only standard Lean axioms. This check leaves the hypotheses in the statements in place. In particular, Lemma 4.2 and the local return test in §4.4 assume Lech's theorem, and the nondense-orbit deduction in Lemma 2.2 assumes the dimension bound.

Lean's `leanchecker` replayed the 20 modules containing declarations. The root module contains only imports. All seven checks on the full declaration export passed. They used `leanchecker` in default and paranoid modes, `lean4lean`, `con-leche`, `con-ron`, the bundled NanoDa and NanoDa 0.4.32.

Both the standard and `--paranoid` runs of `lake comparator` accepted all 40 declarations. They included NanoDa 0.4.32. The comparator checks the proofs against the Lean statements in [Challenge.lean](../comparator/Challenge.lean). Agreement of these statements with the paper was reviewed separately.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
