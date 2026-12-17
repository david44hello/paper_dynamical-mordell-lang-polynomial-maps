-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Irreducible
public import Mathlib.Order.Minimal
public import Mathlib.Algebra.Algebra.Rat

/-!
# Definitions

The objects named in the statements: polynomial self-maps of affine space and their orbits and
return sets (formula (1)), zero sets of polynomials (closed subvarieties), Zariski density, the
coefficient space of polynomial maps of degree at most `d`, finite unions of arithmetic
progressions, multiplicative independence, the Skolem–Mahler–Lech property of a field, and the
evaluation of a power series over `k[[π]]` at a tuple of elements of `π k[[π]]` (Section 4).
-/

@[expose] public section

namespace DMLPoly

open MvPolynomial

/-! ## Maps, orbits, return sets -/

/-- The self-map of `K^n` given by an `n`-tuple of polynomials in `n` variables. -/
noncomputable def polyMap {K : Type*} [CommRing K] {n : ℕ} (f : Fin n → MvPolynomial (Fin n) K) :
    (Fin n → K) → (Fin n → K) :=
  fun x i => eval x (f i)

/-- The forward orbit `𝒪_g(x) = {g^j(x) : j ∈ ℕ}` of formula (1). -/
def orbit {X : Type*} (g : X → X) (x : X) : Set X :=
  Set.range fun j : ℕ => g^[j] x

/-- The return set `N_g(x, Z) = {j ∈ ℕ : g^j(x) ∈ Z}` of formula (1). -/
def returnSet {X : Type*} (g : X → X) (x : X) (Z : Set X) : Set ℕ :=
  {j | g^[j] x ∈ Z}

/-- A set of natural numbers is a finite set together with finitely many progressions
`a + bℕ` with `b > 0`; either part may be empty. -/
def IsFiniteUnionAP (N : Set ℕ) : Prop :=
  ∃ (F : Finset ℕ) (P : Finset (ℕ × ℕ)), (∀ p ∈ P, 0 < p.2) ∧
    N = (F : Set ℕ) ∪ ⋃ p ∈ P, Set.range fun j : ℕ => p.1 + p.2 * j

/-! ## Closed sets and density in affine space -/

/-- The zero set `V(S) ⊆ K^n` of a set `S` of polynomials. The closed subvarieties of affine
`n`-space (closed, reduced, possibly reducible) are exactly these sets. -/
def zeroSet {K : Type*} [CommRing K] {n : ℕ} (S : Set (MvPolynomial (Fin n) K)) :
    Set (Fin n → K) :=
  {x | ∀ p ∈ S, eval x p = 0}

/-- The irreducible components of a subset `W` of a topological space: its maximal irreducible
subsets. -/
def componentsIn {X : Type*} [TopologicalSpace X] (W : Set X) : Set (Set X) :=
  {C | Maximal (fun C : Set X => IsIrreducible C ∧ C ⊆ W) C}

/-- `A ⊆ K^n` is Zariski dense in affine `n`-space: no nonzero polynomial vanishes on all of
`A`. (Over an infinite field such as `ℂ` the Zariski closure of `A` is the zero set of the
polynomials vanishing on `A`, and only the zero polynomial vanishes on all of `K^n`.) -/
def ZariskiDense {K : Type*} [CommRing K] {n : ℕ} (A : Set (Fin n → K)) : Prop :=
  ∀ p : MvPolynomial (Fin n) K, (∀ y ∈ A, eval y p = 0) → p = 0

/-- Every infinite subset of the orbit `𝒪_f(x)` is Zariski dense in affine `n`-space. -/
def InfiniteOrbitSubsetsDense {K : Type*} [CommRing K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) K) (x : Fin n → K) : Prop :=
  ∀ A ⊆ orbit (polyMap f) x, A.Infinite → ZariskiDense A

/-! ## The coefficient space of polynomial maps of degree at most `d` -/

/-- Exponent vectors of the monomials of degree at most `d` in `n` variables. -/
abbrev Exponent (n d : ℕ) : Type := {e : Fin n → Fin (d + 1) // ∑ i, (e i : ℕ) ≤ d}

/-- The coefficient coordinates: one for each coordinate `i` and each monomial of degree at
most `d`. -/
abbrev CoeffIndex (n d : ℕ) : Type := Fin n × Exponent n d

/-- The monomial `∏ x_i ^ e_i` of an exponent vector. -/
noncomputable def expMonomial {K : Type*} [CommRing K] {n d : ℕ} (e : Exponent n d) :
    MvPolynomial (Fin n) K :=
  ∏ i, X i ^ (e.1 i : ℕ)

/-- The polynomial tuple whose `i`-th coordinate has coefficient `c (i, e)` at the monomial `e`. -/
noncomputable def tupleOfCoeffs {K : Type*} [CommRing K] {n d : ℕ} (c : CoeffIndex n d → K) :
    Fin n → MvPolynomial (Fin n) K :=
  fun i => ∑ e : Exponent n d, C (c (i, e)) * expMonomial e

/-- A polynomial tuple has degree exactly `d`: every coordinate has total degree at most `d`
and some coordinate has total degree `d`. -/
def HasDegreeExactly {K : Type*} [CommRing K] {n : ℕ} (f : Fin n → MvPolynomial (Fin n) K)
    (d : ℕ) : Prop :=
  (∀ i, (f i).totalDegree ≤ d) ∧ ∃ i, (f i).totalDegree = d

/-- A proper closed subset of the complex coordinate space `ℂ^ι`: the zero set of a family of
polynomials in the coordinates, and not the whole space. -/
def IsProperClosed {ι : Type*} (E : Set (ι → ℂ)) : Prop :=
  (∃ S : Set (MvPolynomial ι ℂ), E = {c | ∀ p ∈ S, eval c p = 0}) ∧ E ≠ Set.univ

/-! ## Theorem A, stated as propositions

Theorem A is stated here as propositions so that the statements can name it. Its proof for
`n ≥ 2` is not formalized in Lean (see the guide); the statements prove the reductions between
its forms and the case `n = 1`. -/

/-- Theorem A in the form of §5.4 for given `n` and `d`: if the coefficients of `f` are
algebraically independent (over `ℚ`, equivalently over its algebraic closure), then for every
starting point every infinite subset of the orbit is Zariski dense in affine `n`-space. -/
def ThmAAlgIndep (n d : ℕ) : Prop :=
  ∀ c : CoeffIndex n d → ℂ, AlgebraicIndependent ℚ c →
    ∀ x : Fin n → ℂ, InfiniteOrbitSubsetsDense (tupleOfCoeffs c) x

/-- Theorem A for given `n` and `d`: for a very general polynomial map `f` of affine `n`-space
of degree exactly `d` (outside a countable union of proper closed subsets of the coefficient
space), every infinite subset of every orbit is Zariski dense. -/
def ThmA (n d : ℕ) : Prop :=
  ∃ E : ℕ → Set (CoeffIndex n d → ℂ), (∀ i, IsProperClosed (E i)) ∧
    ∀ c ∉ ⋃ i, E i, HasDegreeExactly (tupleOfCoeffs c) d ∧
      ∀ x : Fin n → ℂ, InfiniteOrbitSubsetsDense (tupleOfCoeffs c) x

/-- Theorem A, "In particular", for given `n` and `d`: for a very general `f` the return set of
every starting point to every closed subvariety is a finite set together with finitely many
progressions. -/
def ThmADML (n d : ℕ) : Prop :=
  ∃ E : ℕ → Set (CoeffIndex n d → ℂ), (∀ i, IsProperClosed (E i)) ∧
    ∀ c ∉ ⋃ i, E i, ∀ (x : Fin n → ℂ) (S : Set (MvPolynomial (Fin n) ℂ)),
      IsFiniteUnionAP (returnSet (polyMap (tupleOfCoeffs c)) x (zeroSet S))

/-! ## Multipliers, powering, recurrences -/

/-- `λ_1, …, λ_m` are nonzero and multiplicatively independent: no nontrivial Laurent monomial
in them equals `1`. -/
def MultIndep {k : Type*} [Field k] {m : ℕ} (lam : Fin m → k) : Prop :=
  (∀ i, lam i ≠ 0) ∧ ∀ ν : Fin m → ℤ, ∏ i, lam i ^ ν i = 1 → ν = 0

/-- The unicritical polynomial `P_c(z) = z^d + c`. -/
def unicrit {K : Type*} [CommRing K] (d : ℕ) (c : K) : K → K :=
  fun z => z ^ d + c

/-- The powering map `z ↦ z^d`. -/
def powMap {K : Type*} [Monoid K] (d : ℕ) : K → K :=
  fun z => z ^ d

/-- `M_a^*` of formula (23): `M_a = d^a - 1` if it is odd, and `M_a / 2` if it is even. -/
def Mstar (d a : ℕ) : ℕ :=
  if Even (d ^ a - 1) then (d ^ a - 1) / 2 else d ^ a - 1

/-- The Skolem–Mahler–Lech property of a field `K` (in characteristic zero this is Lech's theorem,
[D, Theorem 1.1]): for every `K`-recurrence sequence `a`, that is
`a(n + d) = γ_{d-1} a(n + d - 1) + ⋯ + γ_0 a(n)` for all `n`, the set of zeroes
`{n | a(n) = 0}` is the union of a finite set and finitely many infinite arithmetic
progressions. -/
def SkolemMahlerLech (K : Type*) [Field K] : Prop :=
  ∀ (E : LinearRecurrence K) (a : ℕ → K), E.IsSolution a → IsFiniteUnionAP {n | a n = 0}

/-! ## Power series over `R = k[[π]]` (Section 4) -/

/-- Exponent vectors with every entry at most `N`. -/
noncomputable def boundedExps (σ : Type*) [Fintype σ] [DecidableEq σ] (N : ℕ) :
    Finset (σ →₀ ℕ) :=
  (Fintype.piFinset fun _ : σ => Finset.range (N + 1)).map
    Finsupp.equivFunOnFinite.symm.toEmbedding

/-- Evaluation `Q(x)` of a power series `Q ∈ R[[x_σ]]`, `R = k[[π]]`, at a tuple `x` of
elements of `π R`. The coefficient of `π^N` in `Q(x)` is the finite sum over the monomials
`x^e` with every exponent at most `N`: every other monomial, and every monomial of total
degree above `N`, lies in `π^{N+1} R` when all `x_s ∈ π R`. This is the `π`-adic limit of the
partial sums, which converges by completeness (proof of Lemma 4.1). -/
noncomputable def psEval {k : Type*} [Field k] {σ : Type*} [Fintype σ] [DecidableEq σ]
    (Q : MvPowerSeries σ (PowerSeries k)) (x : σ → PowerSeries k) : PowerSeries k :=
  PowerSeries.mk fun N =>
    ∑ e ∈ boundedExps σ N, PowerSeries.coeff N (MvPowerSeries.coeff e Q * ∏ s, x s ^ e s)

/-- The point `(w_j, u_j)` of formula (18): tangential coordinates `w_j = A^j w_0` with
`A = diag(λ_1, …, λ_m)`, and the normal coordinate `u_j` (the index `none`). -/
noncomputable def linPoint {k : Type*} [Field k] {m : ℕ} (lam : Fin m → k)
    (w0 : Fin m → PowerSeries k) (u : ℕ → PowerSeries k) (j : ℕ) :
    Option (Fin m) → PowerSeries k :=
  fun o => o.elim (u j) fun i => PowerSeries.C (lam i ^ j) * w0 i

end DMLPoly
