-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DMLPoly.Defs
public import DMLPoly.Proofs.Nondense
public import DMLPoly.Proofs.LocalReturn
public import DMLPoly.Proofs.Forms
public import DMLPoly.Proofs.LinearizeEval
public import DMLPoly.Proofs.Counting
public import DMLPoly.Proofs.Suborbit
public import DMLPoly.Proofs.Moves
public import DMLPoly.Proofs.Exceptional
public import DMLPoly.Proofs.DimOne
public import DMLPoly.Proofs.PowerCount
public import DMLPoly.Proofs.Valuation
public import DMLPoly.Proofs.Tail
public import DMLPoly.Proofs.RootChoice
public import DMLPoly.Proofs.Orbit
public import DMLPoly.Proofs.Assembly
public import DMLPoly.Proofs.Leading
public import DMLPoly.Proofs.Arith
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.Topology.KrullDimension

/-! # Statements

One theorem for each formalized claim of the paper, named by its section, display or number.
-/

@[expose] public section

namespace DMLPoly

open MvPolynomial

/-! ## Section 1 -/

/-- §1, after (1): for an infinite orbit the iterates are distinct. -/
theorem sec1_iterates_distinct {X : Type*} (g : X → X) (x : X) (h : (orbit g x).Infinite) :
    Function.Injective fun j : ℕ => g^[j] x :=
  sec1_iterates_distinct_proof g x h

/-- §1, after (1), and §5.4: for a finite orbit the return set to any target is a finite set
together with finitely many progressions (eventual periodicity). -/
theorem sec1_finite_orbit {X : Type*} (g : X → X) (x : X) (h : (orbit g x).Finite)
    (Z : Set X) : IsFiniteUnionAP (returnSet g x Z) :=
  sec1_finite_orbit_proof g x h Z

/-- Theorem A, "In particular": if every infinite subset of the orbit of `x` is Zariski dense,
then the return set of `x` to every closed subvariety is a finite set together with finitely
many progressions. -/
theorem thmA_in_particular {K : Type*} [CommRing K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) K) (x : Fin n → K) (hx : InfiniteOrbitSubsetsDense f x)
    (S : Set (MvPolynomial (Fin n) K)) :
    IsFiniteUnionAP (returnSet (polyMap f) x (zeroSet S)) :=
  thmA_in_particular_proof f x hx S

/-- §1, after Theorem B: in dimension one the conclusion of Theorem A holds for every
polynomial: every infinite subset of every orbit is Zariski dense in the affine line. -/
theorem sec1_dim_one (f : Fin 1 → MvPolynomial (Fin 1) ℂ) (x : Fin 1 → ℂ) :
    InfiniteOrbitSubsetsDense f x :=
  sec1_dim_one_proof f x

/-- §1, after Theorem B: in dimension one the return sets of every polynomial to every closed
subset are a finite set together with finitely many progressions. -/
theorem sec1_dim_one_DML (f : Fin 1 → MvPolynomial (Fin 1) ℂ) (x : Fin 1 → ℂ)
    (S : Set (MvPolynomial (Fin 1) ℂ)) :
    IsFiniteUnionAP (returnSet (polyMap f) x (zeroSet S)) :=
  sec1_dim_one_DML_proof f x S

/-- §1, before Theorem A: the exceptional set can be taken to be the union of the proper closed
subsets defined over the algebraic numbers. Precisely: the coefficient vectors that are not
algebraically independent over `ℚ` form the union of the zero sets of countably many nonzero
polynomials with rational coefficients, each a proper closed subset; this set does not depend
on a starting point or a target. -/
theorem sec1_exceptional_set (ι : Type) [Fintype ι] :
    ∃ p : ℕ → MvPolynomial ι ℚ, (∀ i, p i ≠ 0) ∧
      (∀ i, IsProperClosed {c : ι → ℂ | aeval c (p i) = 0}) ∧
      {c : ι → ℂ | ¬ AlgebraicIndependent ℚ c} = ⋃ i, {c : ι → ℂ | aeval c (p i) = 0} :=
  sec1_exceptional_set_proof ι

/-- §1, before Theorem A, and §5.4: Theorem A (very general form) follows from its form for
coefficients algebraically independent over `ℚ`, with the exceptional set described in
`sec1_exceptional_set`; off that set the map has degree exactly `d`. -/
theorem thmA_of_alg_indep (n d : ℕ) (hn : 1 ≤ n) (hd : 2 ≤ d) (h : ThmAAlgIndep n d) :
    ThmA n d :=
  thmA_of_alg_indep_proof n d hn hd h

/-- Theorem A, "In particular": Theorem A implies the dynamical Mordell–Lang conclusion for a
very general `f`, every starting point and every closed target. -/
theorem thmA_DML_of_thmA (n d : ℕ) (h : ThmA n d) : ThmADML n d :=
  thmA_DML_of_thmA_proof n d h

/-- §1, after Theorem B: Theorem A and its "In particular" hold in dimension one. -/
theorem thmA_dim_one (d : ℕ) (hd : 2 ≤ d) : ThmA 1 d ∧ ThmADML 1 d :=
  thmA_dim_one_proof d hd

/-! ## Section 1.1 -/

/-- §1.1, after (4): with `F(v) = v`, `v ≠ 0`, `n ≥ 2` and `t` transcendental, the orbit of `v`
under `F(Y) + tY` is infinite (iterates `s_j v` with `s_{j+1} = s_j^d + t s_j`, `s_0 = 1`) and
is contained in a proper closed subset. -/
theorem sec1_1_invariant_line {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    (F : Fin n → MvPolynomial (Fin n) ℂ) (hF : ∀ i, (F i).IsHomogeneous d)
    (v : Fin n → ℂ) (hv0 : v ≠ 0) (hFv : polyMap F v = v) (t : ℂ) (ht : Transcendental ℚ t) :
    (orbit (polyMap fun i => F i + C t * X i) v).Infinite ∧
      ∃ p : MvPolynomial (Fin n) ℂ, p ≠ 0 ∧
        ∀ y ∈ orbit (polyMap fun i => F i + C t * X i) v, eval y p = 0 :=
  sec1_1_invariant_line_proof hn hd F hF v hv0 hFv t ht

/-- §1.1, after (4): coordinatewise powering `[y] ↦ [y^d]` on `ℙ^{n-1}` has exactly
`(d^n - 1)/(d - 1)` fixed points. -/
theorem sec1_1_powering_fixed_count (n d : ℕ) (hd : 2 ≤ d) :
    Nat.card {p : Projectivization ℂ (Fin n → ℂ) //
      ∃ μ : ℂ, (fun i => p.rep i ^ d) = μ • p.rep} = (d ^ n - 1) / (d - 1) :=
  sec1_1_powering_fixed_count_proof n d hd

/-! ## Section 2 -/

/-- Lemma 2.1, consequences of multiplicative independence: no nontrivial Laurent monomial in
the `λ_i` is a root of unity, and distinct `λ_i` remain distinct under positive powers. -/
theorem lemma_2_1_consequences {k : Type*} [Field k] {m : ℕ} {lam : Fin m → k}
    (h : MultIndep lam) :
    (∀ ν : Fin m → ℤ, ν ≠ 0 → ∀ e : ℕ, 0 < e → (∏ i, lam i ^ ν i) ^ e ≠ 1) ∧
      ∀ e : ℕ, 0 < e → ∀ i j, i ≠ j → lam i ^ e ≠ lam j ^ e :=
  lemma_2_1_consequences_proof h

/-- Lemma 2.1, proof: a primitive root of unity of order `d^a - 1` has exact period `a` under
powering `z ↦ z^d` (also §5.2: any primitive `M_a`-th root has period `a`). -/
theorem lemma_2_1_primitive_root_period {K : Type*} [CommRing K] [IsDomain K] {d a : ℕ}
    (hd : 2 ≤ d) (ha : 1 ≤ a) {ζ : K} (hζ : IsPrimitiveRoot ζ (d ^ a - 1)) :
    Function.minimalPeriod (powMap d) ζ = a :=
  lemma_2_1_primitive_root_period_proof hd ha hζ

/-- Lemma 2.1, proof: `0` is not periodic for `z ↦ z^d + c` with `c` transcendental. -/
theorem lemma_2_1_zero_not_periodic {K : Type*} [Field K] [CharZero K] {d : ℕ} (hd : 2 ≤ d)
    {c : K} (hc : Transcendental ℚ c) {b : ℕ} (hb : 1 ≤ b) : (unicrit d c)^[b] 0 ≠ 0 :=
  lemma_2_1_zero_not_periodic_proof hd hc hb

/-- Lemma 2.1, proof: for a nonarchimedean absolute value with `|c| > 1`, every member `z` of a
cycle of `z ↦ z^d + c` has `|z| = |c|^{1/d}`. -/
theorem lemma_2_1_cycle_abs {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hv : IsNonarchimedean v) {d : ℕ} (hd : 2 ≤ d) {c : K} (hc : 1 < v c) {z : K} {b : ℕ}
    (hb : 1 ≤ b) (hz : (unicrit d c)^[b] z = z) : v z ^ d = v c :=
  lemma_2_1_cycle_abs_proof v hv hd hc hb hz

/-- Formula (7): with also `|d| = 1`, the multiplier of a cycle of exact period dividing `b`
of `z ↦ z^d + c` through `z` has `|λ| = |c|^{b(d-1)/d}`. -/
theorem eq_7 {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    {d : ℕ} (hd : 2 ≤ d) (hdv : v (d : K) = 1) {c : K} (hc : 1 < v c) {z : K} {b : ℕ}
    (hb : 1 ≤ b) (hz : (unicrit d c)^[b] z = z) :
    v (∏ j ∈ Finset.range b, ((d : K) * ((unicrit d c)^[j] z) ^ (d - 1))) ^ d =
      v c ^ (b * (d - 1)) :=
  eq_7_proof v hv hd hdv hc hb hz

/-- Lemma 2.2, proof: for a continuous closed self-map of a Noetherian space the closures of
the orbit tails stabilize, the stabilized set maps onto itself, and its irreducible components
are permuted. -/
theorem lemma_2_2_tail_closures {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] (g : X → X) (hg : Continuous g) (hgc : IsClosedMap g)
    (x : X) :
    ∃ m : ℕ, (∀ m' ≥ m, closure (orbit g (g^[m'] x)) = closure (orbit g (g^[m] x))) ∧
      g '' closure (orbit g (g^[m] x)) = closure (orbit g (g^[m] x)) ∧
      Set.BijOn (fun C => g '' C) (componentsIn (closure (orbit g (g^[m] x))))
        (componentsIn (closure (orbit g (g^[m] x)))) :=
  lemma_2_2_tail_closures_proof g hg hgc x

/-- Lemma 2.2, second claim, from its first claim: let `g` be a continuous closed self-map of a
Noetherian `T1` space such that every proper irreducible closed subset mapped onto itself by a
positive iterate has dimension at most one (the first claim of Lemma 2.2, an explicit hypothesis
here). If the orbit of `x` is not dense, then the return set of `x` to every closed set is a finite
set together with finitely many progressions. -/
theorem lemma_2_2_nondense {X : Type*} [TopologicalSpace X] [T1Space X]
    [TopologicalSpace.NoetherianSpace X] (g : X → X) (hg : Continuous g) (hgc : IsClosedMap g)
    (hdim : ∀ C : Set X, IsClosed C → IsIrreducible C → C ≠ Set.univ →
      (∃ b : ℕ, 0 < b ∧ g^[b] '' C = C) → topologicalKrullDim C ≤ 1)
    (x : X) (hx : ¬ Dense (orbit g x)) (Z : Set X) (hZ : IsClosed Z) :
    IsFiniteUnionAP (returnSet g x Z) :=
  lemma_2_2_nondense_proof g hg hgc hdim x hx Z hZ

/-! ## Section 4 -/

/-- §3.2, boundary claim, and §4.1: if forms `F_1, …, F_n` of degree `d` over `k` have no common
zero in `k^n` other than `0`, then for every nonzero `y ∈ k[[π]]^n` the least order of the
`F_i(y)` is `d` times the least order of the `y_i`. -/
theorem sec3_2_order_of_forms {k : Type*} [Field k] {n d : ℕ}
    (F : Fin n → MvPolynomial (Fin n) k) (hF : ∀ i, (F i).IsHomogeneous d)
    (hzero : ∀ z : Fin n → k, (∀ i, eval z (F i) = 0) → z = 0)
    (y : Fin n → PowerSeries k) (hy : y ≠ 0) :
    ⨅ i, (aeval y (F i)).order = (d : ℕ∞) * ⨅ i, (y i).order :=
  sec3_2_order_of_forms_proof F hF hzero y hy

/-- Formula (14): in the integral presentation (13), with integral lower terms `g_j` (standing
for `π^{N(d-j)} f_j`), if `Y ∈ R^n` has a unit entry and `0 ≠ U ∈ πR`, then the first `n`
entries of the image reduce to `F(Y mod π)`, some entry of `F(Y mod π)` is nonzero, and the last
entry `π^{N(d-1)} U^d` has order `d · ord U + N(d - 1)`. -/
theorem eq_14 {k : Type*} [Field k] {n d : ℕ} (N : ℕ) (hd : 1 ≤ d)
    (F : Fin n → MvPolynomial (Fin n) k) (hF : ∀ i, (F i).IsHomogeneous d)
    (hzero : ∀ z : Fin n → k, (∀ i, eval z (F i) = 0) → z = 0)
    (g : ℕ → Fin n → MvPolynomial (Fin n) (PowerSeries k)) (Y : Fin n → PowerSeries k)
    (hY : ∃ i, PowerSeries.constantCoeff (Y i) ≠ 0) (U : PowerSeries k)
    (hU : PowerSeries.constantCoeff U = 0) (hU0 : U ≠ 0) :
    (∀ i, PowerSeries.constantCoeff
        (aeval Y (F i) + ∑ j ∈ Finset.range d, eval Y (g j i) * U ^ (d - j)) =
        eval (fun l => PowerSeries.constantCoeff (Y l)) (F i)) ∧
      (∃ i, eval (fun l => PowerSeries.constantCoeff (Y l)) (F i) ≠ 0) ∧
      (PowerSeries.X ^ (N * (d - 1)) * U ^ d).order =
        (d : ℕ∞) * U.order + ((N * (d - 1) : ℕ) : ℕ∞) :=
  eq_14_proof N hd F hF hzero g Y hY U hU hU0

/-- Formulas (14) and (18): if `v(U_{j+1}) = d v(U_j) + N(d-1)`, then along the progression of
step `b` the normal valuation grows at least like `D^j` with `D = d^b`. -/
theorem eq_18_growth {d N : ℕ} (V : ℕ → ℕ) (hV : ∀ j, V (j + 1) = d * V j + N * (d - 1))
    (b j : ℕ) : (d ^ b) ^ j * V 0 ≤ V (b * j) :=
  eq_18_growth_proof V hV b j

/-- Lemma 4.1: let `S = (S_u, S_1, …, S_m)` be power series over `R = k[[π]]` in `(u, z_1, …, z_m)`
whose normal component has order at least two and whose tangential components are
`λ_i z_i` plus terms of order at least two, with `λ_i` nonzero and multiplicatively independent.
Then there is a change of coordinates `W = (u, w)` over `R`, tangent to the identity, with formal
inverse `U` over `R`, such that `w_i ∘ S = λ_i w_i` (16); `W` and `U` map `(πR)^{m+1}` to
itself, are inverse bijections there, and (16) holds at every point of `(πR)^{m+1}`. -/
theorem lemma_4_1 {k : Type*} [Field k] {m : ℕ}
    (lam : Fin m → k) (hlam : MultIndep lam)
    (S : Option (Fin m) → MvPowerSeries (Option (Fin m)) (PowerSeries k))
    (hu : 2 ≤ (S none).order)
    (hz : ∀ i, 2 ≤ (S (some i) - PowerSeries.C (lam i) • MvPowerSeries.X (some i)).order) :
    ∃ W U : Option (Fin m) → MvPowerSeries (Option (Fin m)) (PowerSeries k),
      W none = MvPowerSeries.X none ∧ U none = MvPowerSeries.X none ∧
      (∀ i, 2 ≤ (W i - MvPowerSeries.X i).order) ∧
      (∀ i, 2 ≤ (U i - MvPowerSeries.X i).order) ∧
      (∀ i, MvPowerSeries.subst W (U i) = MvPowerSeries.X i) ∧
      (∀ i, MvPowerSeries.subst U (W i) = MvPowerSeries.X i) ∧
      (∀ i, MvPowerSeries.subst S (W (some i)) = PowerSeries.C (lam i) • W (some i)) ∧
      ∀ x : Option (Fin m) → PowerSeries k, (∀ i, PowerSeries.constantCoeff (x i) = 0) →
        (∀ i, PowerSeries.constantCoeff (psEval (W i) x) = 0) ∧
        (∀ i, PowerSeries.constantCoeff (psEval (U i) x) = 0) ∧
        (∀ i, psEval (U i) (fun j => psEval (W j) x) = x i) ∧
        (∀ i, psEval (W i) (fun j => psEval (U j) x) = x i) ∧
        ∀ i, psEval (W (some i)) (fun j => psEval (S j) x) =
          PowerSeries.C (lam i) * psEval (W (some i)) x :=
  lemma_4_1_proof lam hlam S hu hz

/-- Lemma 4.2, given Lech's theorem ([D, Theorem 1.1]) for the residue field `k`: with
`w_j = A^j w_0`, `w_0 ∈ (π R)^m`, `0 ≠ u_j ∈ π R`, `v(u_j) ≥ D^j v(u_0)` and multiplicatively
independent `λ_i ∈ k^×`, every `Q ∈ R[[w, u]]` either vanishes at `(w_j, u_j)` for every `j`
or for only finitely many `j`. -/
theorem lemma_4_2 {k : Type*} [Field k] [CharZero k] (hSML : SkolemMahlerLech k) {m : ℕ}
    (lam : Fin m → k) (hlam : MultIndep lam) (w0 : Fin m → PowerSeries k)
    (hw0 : ∀ i, PowerSeries.constantCoeff (w0 i) = 0) (u : ℕ → PowerSeries k)
    (hu0 : ∀ j, u j ≠ 0) (hu : ∀ j, PowerSeries.constantCoeff (u j) = 0) {D : ℕ} (hD : 2 ≤ D)
    (hgrowth : ∀ j, ((D ^ j : ℕ) : ℕ∞) * (u 0).order ≤ (u j).order)
    (Q : MvPowerSeries (Option (Fin m)) (PowerSeries k)) :
    (∀ j, psEval Q (linPoint lam w0 u j) = 0) ∨
      {j : ℕ | psEval Q (linPoint lam w0 u j) = 0}.Finite :=
  lemma_4_2_proof hSML lam hlam w0 hw0 u hu0 hu hD hgrowth Q

/-- §4.4, proof of Theorem B, the test along one progression (Lemmas 4.1 and 4.2 together),
given Lech's theorem ([D, Theorem 1.1]) for `k`: let the return map `S` over `R = k[[π]]` have
normal component divisible by `u^D`, `D ≥ 2`, and tangential components `λ_i z_i` plus terms of
order at least two, with `λ_i` nonzero and multiplicatively independent. For an orbit
`x_{j+1} = S(x_j)` starting in `(πR)^{m+1}` with every normal coordinate nonzero, every
`Q ∈ R[[u, z]]` vanishes at `x_j` either for every `j` or for only finitely many `j`. -/
theorem sec4_4_local_return {k : Type*} [Field k] [CharZero k]
    (hSML : SkolemMahlerLech k) {m D : ℕ} (hD : 2 ≤ D)
    (lam : Fin m → k) (hlam : MultIndep lam)
    (S : Option (Fin m) → MvPowerSeries (Option (Fin m)) (PowerSeries k))
    (hu : MvPowerSeries.X none ^ D ∣ S none)
    (hz : ∀ i, 2 ≤ (S (some i) - PowerSeries.C (lam i) • MvPowerSeries.X (some i)).order)
    (x : ℕ → Option (Fin m) → PowerSeries k)
    (hx : ∀ i, PowerSeries.constantCoeff (x 0 i) = 0)
    (hs : ∀ j i, x (j + 1) i = psEval (S i) (x j))
    (hne : ∀ j, x j none ≠ 0)
    (Q : MvPowerSeries (Option (Fin m)) (PowerSeries k)) :
    (∀ j, psEval Q (x j) = 0) ∨ {j : ℕ | psEval Q (x j) = 0}.Finite :=
  sec4_4_local_return_proof hSML hD lam hlam S hu hz x hx hs hne Q

/-- §4.4, end of the proof of Theorem B: if, after `j₀` initial times, on each progression
`j₀ + r + bℕ` (`r < b`) membership in `N` is the simultaneous truth of finitely many tests, each
true at every time of the progression or at only finitely many, then `N` is a finite set
together with finitely many progressions. -/
theorem sec4_4_assembly (N : Set ℕ) (j₀ b : ℕ) (hb : 0 < b) (ι : ℕ → Type*)
    [∀ r, Finite (ι r)] (P : (r : ℕ) → ι r → ℕ → Prop)
    (hN : ∀ r < b, ∀ k, j₀ + r + b * k ∈ N ↔ ∀ i, P r i k)
    (hP : ∀ r < b, ∀ i, (∀ k, P r i k) ∨ {k | P r i k}.Finite) : IsFiniteUnionAP N :=
  sec4_4_assembly_proof N j₀ b hb ι P hN hP

/-! ## Section 5 -/

/-- §5.4, first paragraph, density of subsequences: if the orbit of `x` is Zariski dense, then
every subsequence `f^{a + bk}(x)`, `b > 0`, of the orbit is Zariski dense. -/
theorem sec5_4_dense_progressions {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ)
    (hx : ZariskiDense (orbit (polyMap f) x)) (a b : ℕ) (hb : 0 < b) :
    ZariskiDense (Set.range fun k : ℕ => (polyMap f)^[a + b * k] x) :=
  sec5_4_dense_progressions_proof f x hx a b hb

/-- §5.4, second paragraph: if the return sets of `x` to all closed subsets are finite sets
together with finitely many progressions (Theorem B with Lemma 1.1), and every subsequence
`f^{a + bk}(x)`, `b > 0`, of the orbit is Zariski dense (first paragraph), then every infinite
subset of the orbit is Zariski dense. -/
theorem sec5_4_final_step {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ)
    (hB : ∀ S : Set (MvPolynomial (Fin n) ℂ),
      IsFiniteUnionAP (returnSet (polyMap f) x (zeroSet S)))
    (hsub : ∀ a b : ℕ, 0 < b → ZariskiDense (Set.range fun k : ℕ => (polyMap f)^[a + b * k] x)) :
    InfiniteOrbitSubsetsDense f x :=
  sec5_4_final_step_proof f x hB hsub

/-- Proposition 5.1, proof: the `r`-th iterate of the coordinatewise power map
`o(x) = (x_1^d, …, x_n^d)` has exactly `d^{nr}` fixed points in `ℂ^n`, and each is simple: the
diagonal derivative `d^r x_i^{d^r - 1} - 1` of `o^r(x) - x` is nonzero there. -/
theorem sec5_1_power_fixed_points (n d r : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r) :
    Nat.card {x : Fin n → ℂ // ∀ i, x i ^ (d ^ r) = x i} = d ^ (n * r) ∧
      ∀ x : Fin n → ℂ, (∀ i, x i ^ (d ^ r) = x i) →
        ∀ i, (d : ℂ) ^ r * x i ^ (d ^ r - 1) - 1 ≠ 0 :=
  sec5_1_power_fixed_points_proof n d r hd hr

/-- Proposition 5.1, completion of the proof: the coordinate moves (replace one entry by a point
of the same exact period under powering) and the ratio moves (replace `ξ_i / ξ_j`, `j ≠ i`,
`ξ_j ≠ 0`, by a point of the same exact period, keeping the other entries) connect every tuple
of exact period `b` under coordinatewise powering to every other one, and only to those. -/
theorem sec5_2_tuple_connectivity {n d b : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (hb : 1 ≤ b)
    (x y : Fin n → ℂ) (hx : Function.minimalPeriod (powMap d) x = b) :
    Relation.EqvGen (fun v w : Fin n → ℂ =>
      ∃ i : Fin n, (∀ k, k ≠ i → v k = w k) ∧
        (Function.minimalPeriod (powMap d) (v i) = Function.minimalPeriod (powMap d) (w i) ∨
          ∃ j, j ≠ i ∧ v j ≠ 0 ∧ Function.minimalPeriod (powMap d) (v i / v j) =
            Function.minimalPeriod (powMap d) (w i / w j))) x y ↔
      Function.minimalPeriod (powMap d) y = b :=
  sec5_2_tuple_connectivity_proof hn hd hb x y hx

/-- §5.2: a nonzero point of period `a` under powering has order dividing `M_a = d^a - 1`. -/
theorem sec5_2_period_order {K : Type*} [Field K] {d a : ℕ} {z : K} (hz0 : z ≠ 0)
    (hz : (powMap d)^[a] z = z) : z ^ (d ^ a - 1) = 1 :=
  sec5_2_period_order_proof hz0 hz

/-- Formula (24): for `a > 1`, `M_a^* ≥ (d^a - 1)/2 > d^{a-1} - 1`, and `M_a^*` divides
`d^a - 1`. -/
theorem eq_24 {d a : ℕ} (hd : 2 ≤ d) (ha : 2 ≤ a) :
    ((d : ℚ) ^ a - 1) / 2 ≤ Mstar d a ∧ ((d : ℚ) ^ a - 1) / 2 > (d : ℚ) ^ (a - 1) - 1 ∧
      Mstar d a ∣ d ^ a - 1 :=
  eq_24_proof hd ha

/-- §5.2, after (23): `M_a^*` divides `d^r - 1` exactly when `a` divides `r`; so the least
positive exponent with this property is `a`. -/
theorem sec5_2_Mstar_dvd_iff {d a r : ℕ} (hd : 2 ≤ d) (ha : 1 ≤ a) (hr : 1 ≤ r) :
    Mstar d a ∣ d ^ r - 1 ↔ a ∣ r :=
  sec5_2_Mstar_dvd_iff_proof hd ha hr

/-- §5.2, after (23): if a root of unity has order divisible by `M_a^*` and is periodic with
period `r` under powering, then `a ∣ r`. -/
theorem sec5_2_Mstar_period {K : Type*} [Field K] {d a r : ℕ} (hd : 2 ≤ d) (ha : 1 ≤ a)
    (hr : 1 ≤ r) {z : K} (hz0 : 0 < orderOf z) (hz : Mstar d a ∣ orderOf z)
    (hzr : (powMap d)^[r] z = z) : a ∣ r :=
  sec5_2_Mstar_period_proof hd ha hr hz0 hz hzr

/-- §5.2, "Choice of roots": given `η` of order `L`, one may choose `ζ` of order `M` so that
`ζ/η` has order `lcm(M, L)` or half of it, with the loss of the factor two only at equal
positive `2`-adic exponents. -/
theorem sec5_2_choice_of_roots {L M : ℕ} (hL : 0 < L) (hM : 0 < M) {η : ℂ}
    (hη : orderOf η = L) :
    ∃ ζ : ℂ, orderOf ζ = M ∧
      (orderOf (ζ / η) = Nat.lcm M L ∨ 2 * orderOf (ζ / η) = Nat.lcm M L) ∧
      (padicValNat 2 M ≠ padicValNat 2 L ∨ padicValNat 2 M = 0 →
        orderOf (ζ / η) = Nat.lcm M L) :=
  sec5_2_choice_of_roots_proof hL hM hη

/-- §5.2, "In particular": with `M = M_a` and `L = M_{a'}` the ratio can be chosen with exact
period `lcm(a, a')` under powering. -/
theorem sec5_2_ratio_period {d a a' : ℕ} (hd : 2 ≤ d) (ha : 1 ≤ a) (ha' : 1 ≤ a') {η : ℂ}
    (hη : orderOf η = d ^ a' - 1) :
    ∃ ζ : ℂ, orderOf ζ = d ^ a - 1 ∧
      Function.minimalPeriod (powMap d) (ζ / η) = Nat.lcm a a' :=
  sec5_2_ratio_period_proof hd ha ha' hη

/-- §5.2, "More generally": if the order of `η` divides `M_s`, a numerator of order `M_s` can be
chosen so that the ratio has exact period `s`. -/
theorem sec5_2_ratio_period_general {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) {η : ℂ}
    (hη0 : 0 < orderOf η) (hη : orderOf η ∣ d ^ s - 1) :
    ∃ ζ : ℂ, orderOf ζ = d ^ s - 1 ∧ Function.minimalPeriod (powMap d) (ζ / η) = s :=
  sec5_2_ratio_period_general_proof hd hs hη0 hη

/-- §5.2, the small cases: for `d = 2` all `M_a` (`a ≥ 1`) are odd and `1` is the only nonzero
fixed point of squaring; for `d = 3`, `M_1^* = 1` and `M_2^* = 4`, a point of order `4` has
period two under cubing, and a point of order `8` divided by a point of order `2` has
order `8`. -/
theorem sec5_2_small_cases :
    (∀ a : ℕ, 1 ≤ a → Odd (2 ^ a - 1)) ∧ (∀ z : ℂ, z ≠ 0 → z ^ 2 = z → z = 1) ∧
      Mstar 3 1 = 1 ∧ Mstar 3 2 = 4 ∧
      (∀ z : ℂ, orderOf z = 4 → Function.minimalPeriod (powMap 3) z = 2) ∧
      ∀ ζ η : ℂ, orderOf ζ = 8 → orderOf η = 2 → orderOf (ζ / η) = 8 :=
  sec5_2_small_cases_proof

/-- Formula (25), the first inequality, as counting: if `g^r` has exactly `c r` fixed points for
every divisor `r` of `b`, then at least `c b - ∑_{r ∣ b, r < b} c r` points have exact period `b`. -/
theorem eq_25_first {X : Type*} (g : X → X) {b : ℕ} (hb : 1 ≤ b) (c : ℕ → ℕ)
    (hfin : ∀ r ∈ b.divisors, (Function.fixedPoints (g^[r])).Finite)
    (hc : ∀ r ∈ b.divisors, (Function.fixedPoints (g^[r])).ncard = c r) :
    (c b : ℤ) - ∑ r ∈ b.properDivisors, (c r : ℤ) ≤
      ({y | Function.minimalPeriod g y = b}.ncard : ℤ) :=
  eq_25_first_proof g hb c hfin hc

/-- Formula (25), the second inequality: `∑_{r ∣ b, r < b} d^{nr} ≤ b d^{nb/2}`. -/
theorem eq_25 {n d b : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b) :
    (∑ r ∈ b.properDivisors, (d : ℝ) ^ (n * r)) ≤ b * (d : ℝ) ^ ((n * b : ℝ) / 2) :=
  eq_25_proof hd hb

/-- §5.3, end of the proof of Proposition 5.2: for `n ≥ 2` the lower bound of (25) exceeds any
bound `Δ d^b` for all large `b`. -/
theorem sec5_3_count_exceeds {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) (Δ : ℝ) :
    ∀ᶠ b : ℕ in Filter.atTop,
      (d : ℝ) ^ (n * b) - b * (d : ℝ) ^ ((n * b : ℝ) / 2) > Δ * (d : ℝ) ^ b :=
  sec5_3_count_exceeds_proof hn hd Δ

end DMLPoly
