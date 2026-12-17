-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DMLPoly.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Algebra.Rat

/-! # Orbits: eventual periodicity, return sets, dimension one, and the invariant line of §1.1 -/

@[expose] public section

namespace DMLPoly
open MvPolynomial

/-! ## Eventual periodicity of a finite orbit -/

/-- If `g^[i] x = g^[i + p] x`, then the orbit is periodic with period `p` from `i` on. -/
theorem iterate_add_mul_period {X : Type*} (g : X → X) (x : X) {i p : ℕ}
    (h : g^[i] x = g^[i + p] x) (m k : ℕ) : g^[i + m + p * k] x = g^[i + m] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e1 : i + m + p * (k + 1) = m + p * k + (i + p) := by ring
    rw [e1, Function.iterate_add_apply, ← h, ← Function.iterate_add_apply]
    have e2 : m + p * k + i = i + m + p * k := by ring
    rw [e2, ih]

/-- Every `m ≥ i` is `i + r + p k` with `r = (m - i) % p` (and `r < p` when `p > 0`). -/
theorem decomp_of_le {i p m : ℕ} (hm : i ≤ m) :
    i + (m - i) % p + p * ((m - i) / p) = m := by
  have := Nat.mod_add_div (m - i) p
  omega

/-- A coincidence of two iterates gives a coincidence `g^[i] x = g^[i + p] x` with `p > 0`. -/
theorem exists_period_of_not_injective {X : Type*} (g : X → X) (x : X)
    (hinj : ¬ Function.Injective fun j : ℕ => g^[j] x) :
    ∃ i p, 0 < p ∧ g^[i] x = g^[i + p] x := by
  simp only [Function.Injective, not_forall] at hinj
  obtain ⟨a, b, hab, hne⟩ := hinj
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨a, b - a, by omega, by rw [Nat.add_sub_cancel' hlt.le]; exact hab⟩
  · exact ⟨b, a - b, by omega, by rw [Nat.add_sub_cancel' hlt.le]; exact hab.symm⟩

/-- Under a coincidence every iterate is one of the first `i + p`. -/
theorem iterate_mem_of_period {X : Type*} (g : X → X) (x : X) {i p : ℕ} (hp : 0 < p)
    (h : g^[i] x = g^[i + p] x) (m : ℕ) : ∃ k < i + p, g^[k] x = g^[m] x := by
  by_cases hm : m < i
  · exact ⟨m, by omega, rfl⟩
  · refine ⟨i + (m - i) % p, by have := Nat.mod_lt (m - i) hp; omega, ?_⟩
    have key := iterate_add_mul_period g x h ((m - i) % p) ((m - i) / p)
    rw [decomp_of_le (by omega)] at key
    exact key.symm

/-- For an infinite orbit the iterates are distinct. -/
theorem iterates_distinct_aux {X : Type*} (g : X → X) (x : X) (h : (orbit g x).Infinite) :
    Function.Injective fun j : ℕ => g^[j] x := by
  by_contra hinj
  obtain ⟨i, p, hp, hip⟩ := exists_period_of_not_injective g x hinj
  apply h
  apply ((Set.finite_Iio (i + p)).image fun k => g^[k] x).subset
  rintro _ ⟨m, rfl⟩
  obtain ⟨k, hk, hmk⟩ := iterate_mem_of_period g x hp hip m
  exact ⟨k, hk, hmk⟩

/-- Under a coincidence `g^[i] x = g^[i + p] x`, `p > 0`, every return set is a finite set
together with finitely many progressions of step `p`. -/
theorem returnSet_of_period {X : Type*} (g : X → X) (x : X) {i p : ℕ} (hp : 0 < p)
    (h : g^[i] x = g^[i + p] x) (Z : Set X) : IsFiniteUnionAP (returnSet g x Z) := by
  classical
  refine ⟨(Finset.range i).filter (fun m => g^[m] x ∈ Z),
    ((Finset.range p).filter (fun r => g^[i + r] x ∈ Z)).image (fun r => (i + r, p)), ?_, ?_⟩
  · intro q hq
    simp only [Finset.mem_image] at hq
    obtain ⟨r, -, rfl⟩ := hq
    exact hp
  · ext m
    simp only [returnSet, Set.mem_ofPred_eq, Set.mem_union, Finset.coe_filter, Finset.mem_range,
      Set.mem_iUnion, Set.mem_range, Finset.mem_image, Finset.mem_filter, exists_prop]
    constructor
    · intro hm
      by_cases hmi : m < i
      · exact Or.inl ⟨hmi, hm⟩
      · right
        have key := iterate_add_mul_period g x h ((m - i) % p) ((m - i) / p)
        rw [decomp_of_le (by omega)] at key
        refine ⟨(i + (m - i) % p, p), ⟨(m - i) % p, ⟨Nat.mod_lt _ hp, ?_⟩, rfl⟩,
          (m - i) / p, decomp_of_le (by omega)⟩
        rw [← key]
        exact hm
    · rintro (⟨-, hm⟩ | ⟨q, ⟨r, ⟨-, hrZ⟩, rfl⟩, k, rfl⟩)
      · exact hm
      · rw [iterate_add_mul_period g x h r k]
        exact hrZ

/-- For a finite orbit the return set to any target is a finite set together with finitely many
progressions. -/
theorem finite_orbit_aux {X : Type*} (g : X → X) (x : X) (h : (orbit g x).Finite)
    (Z : Set X) : IsFiniteUnionAP (returnSet g x Z) := by
  have hinj : ¬ Function.Injective fun j : ℕ => g^[j] x :=
    fun hi => Set.infinite_range_of_injective hi h
  obtain ⟨i, p, hp, hip⟩ := exists_period_of_not_injective g x hinj
  exact returnSet_of_period g x hp hip Z

theorem sec1_iterates_distinct_proof {X : Type*} (g : X → X) (x : X) (h : (orbit g x).Infinite) :
    Function.Injective fun j : ℕ => g^[j] x :=
  iterates_distinct_aux g x h

theorem sec1_finite_orbit_proof {X : Type*} (g : X → X) (x : X) (h : (orbit g x).Finite)
    (Z : Set X) : IsFiniteUnionAP (returnSet g x Z) :=
  finite_orbit_aux g x h Z

/-! ## Theorem A, "In particular" -/

theorem thmA_in_particular_proof {K : Type*} [CommRing K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) K) (x : Fin n → K) (hx : InfiniteOrbitSubsetsDense f x)
    (S : Set (MvPolynomial (Fin n) K)) :
    IsFiniteUnionAP (returnSet (polyMap f) x (zeroSet S)) := by
  by_cases hfin : (orbit (polyMap f) x).Finite
  · exact finite_orbit_aux _ _ hfin _
  have hinj := iterates_distinct_aux _ _ hfin
  by_cases hR : (returnSet (polyMap f) x (zeroSet S)).Finite
  · exact ⟨hR.toFinset, ∅, by simp, by simp⟩
  have hdense := hx ((fun j => (polyMap f)^[j] x) '' returnSet (polyMap f) x (zeroSet S))
    (by rintro _ ⟨j, -, rfl⟩; exact ⟨j, rfl⟩) (Set.Infinite.image hinj.injOn hR)
  have hS : ∀ q ∈ S, q = 0 := fun q hq =>
    hdense q (by rintro _ ⟨j, hj, rfl⟩; exact hj q hq)
  refine ⟨∅, {(0, 1)}, by simp, ?_⟩
  ext m
  simp only [returnSet, zeroSet, Set.mem_ofPred_eq, Finset.coe_empty, Set.empty_union,
    Finset.mem_singleton, Set.mem_iUnion, Set.mem_range, exists_prop, exists_eq_left,
    zero_add, one_mul, exists_eq, iff_true]
  intro q hq
  rw [hS q hq, map_zero]

/-! ## Dimension one -/

theorem sec1_dim_one_proof (f : Fin 1 → MvPolynomial (Fin 1) ℂ) (x : Fin 1 → ℂ) :
    InfiniteOrbitSubsetsDense f x := by
  intro A _ hA p hp
  have hinf : ((fun y : Fin 1 → ℂ => y 0) '' A).Infinite :=
    hA.image (fun y _ z _ h => funext fun i => by rw [Subsingleton.elim i 0]; exact h)
  refine MvPolynomial.funext_set (fun _ => (fun y : Fin 1 → ℂ => y 0) '' A) (fun _ => hinf) ?_
  intro z hz
  obtain ⟨y, hy, hyz⟩ := hz 0 (Set.mem_univ _)
  have hzy : z = y := funext fun i => by rw [Subsingleton.elim i 0]; exact hyz.symm
  subst hzy
  simp [hp z hy]

theorem sec1_dim_one_DML_proof (f : Fin 1 → MvPolynomial (Fin 1) ℂ) (x : Fin 1 → ℂ)
    (S : Set (MvPolynomial (Fin 1) ℂ)) :
    IsFiniteUnionAP (returnSet (polyMap f) x (zeroSet S)) :=
  thmA_in_particular_proof f x (sec1_dim_one_proof f x) S

/-! ## §1.1: the invariant line -/

/-- A homogeneous polynomial of degree `d` scales by `s^d`. -/
theorem eval_smul_of_isHomogeneous {σ R : Type*} [CommRing R] {F : MvPolynomial σ R} {d : ℕ}
    (hF : F.IsHomogeneous d) (s : R) (v : σ → R) : eval (s • v) F = s ^ d * eval v F := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdeg := hF.degree_eq_sum_deg_support he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hdeg]
  ring

/-- The scalars `s_j` of §1.1: `s_0 = 1`, `s_{j+1} = s_j^d + t s_j`. -/
noncomputable def lineScalar (d : ℕ) (t : ℂ) : ℕ → ℂ
  | 0 => 1
  | j + 1 => lineScalar d t j ^ d + t * lineScalar d t j

/-- The polynomials `P_j ∈ ℚ[X]` with `s_j = P_j(t)`. -/
noncomputable def linePoly (d : ℕ) : ℕ → Polynomial ℚ
  | 0 => 1
  | j + 1 => linePoly d j ^ d + Polynomial.X * linePoly d j

theorem aeval_linePoly (d : ℕ) (t : ℂ) (j : ℕ) :
    Polynomial.aeval t (linePoly d j) = lineScalar d t j := by
  induction j with
  | zero => simp [linePoly, lineScalar]
  | succ j ih => simp [linePoly, lineScalar, ih]

/-- The values `P_j(1)` increase strictly: `P_{j+1}(1) = P_j(1)^d + P_j(1)`. -/
theorem linePoly_eval_one_strictMono (d : ℕ) : StrictMono fun j => (linePoly d j).eval 1 := by
  have hpos : ∀ j, 0 < (linePoly d j).eval 1 := by
    intro j
    induction j with
    | zero => simp [linePoly]
    | succ j ih =>
      have := pow_pos ih d
      simp only [linePoly, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_X, one_mul]
      linarith
  apply strictMono_nat_of_lt_succ
  intro j
  have := pow_pos (hpos j) d
  simp only [linePoly, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_X, one_mul]
  linarith

/-- For transcendental `t` the scalars `s_j` are pairwise distinct. -/
theorem lineScalar_injective (d : ℕ) {t : ℂ} (ht : Transcendental ℚ t) :
    Function.Injective (lineScalar d t) := by
  intro i j hij
  by_contra hne
  apply ht
  refine ⟨linePoly d i - linePoly d j, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (Polynomial.eval 1) h0
    simp only [Polynomial.eval_sub, Polynomial.eval_zero, sub_eq_zero] at h1
    exact hne ((linePoly_eval_one_strictMono d).injective h1)
  · simp [aeval_linePoly, hij]

/-- The orbit of `v` is `s_j • v`. -/
theorem iterate_line {n d : ℕ} (F : Fin n → MvPolynomial (Fin n) ℂ)
    (hF : ∀ i, (F i).IsHomogeneous d) (v : Fin n → ℂ) (hFv : polyMap F v = v) (t : ℂ) (j : ℕ) :
    (polyMap fun i => F i + C t * X i)^[j] v = lineScalar d t j • v := by
  induction j with
  | zero => simp [lineScalar]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    funext i
    have hi : eval v (F i) = v i := congrFun hFv i
    simp only [polyMap, map_add, map_mul, eval_C, eval_X, eval_smul_of_isHomogeneous (hF i), hi,
      lineScalar, Pi.smul_apply, smul_eq_mul]
    ring

-- `hd : 2 ≤ d` belongs to the frozen statement; the proof does not need it.
set_option linter.unusedVariables false in
theorem sec1_1_invariant_line_proof {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    (F : Fin n → MvPolynomial (Fin n) ℂ) (hF : ∀ i, (F i).IsHomogeneous d)
    (v : Fin n → ℂ) (hv0 : v ≠ 0) (hFv : polyMap F v = v) (t : ℂ) (ht : Transcendental ℚ t) :
    (orbit (polyMap fun i => F i + C t * X i) v).Infinite ∧
      ∃ p : MvPolynomial (Fin n) ℂ, p ≠ 0 ∧
        ∀ y ∈ orbit (polyMap fun i => F i + C t * X i) v, eval y p = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by
    by_contra hcon
    exact hv0 (funext fun i => by_contra fun h => hcon ⟨i, h⟩)
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨b, hb⟩ := exists_ne a
  have horb : orbit (polyMap fun i => F i + C t * X i) v =
      Set.range fun j => lineScalar d t j • v := by
    unfold orbit
    congr 1
    funext j
    exact iterate_line F hF v hFv t j
  refine ⟨?_, C (v a) * X b - C (v b) * X a, ?_, ?_⟩
  · rw [horb]
    apply Set.infinite_range_of_injective
    intro i j hij
    apply lineScalar_injective d ht
    have h1 := congrFun hij a
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    exact mul_right_cancel₀ ha h1
  · intro h0
    have h1 := congrArg (eval (Pi.single b 1)) h0
    simp only [map_sub, map_mul, eval_C, eval_X, Pi.single_eq_same,
      Pi.single_eq_of_ne hb.symm, mul_one, mul_zero, sub_zero,
      map_zero] at h1
    exact ha h1
  · rw [horb]
    rintro _ ⟨j, rfl⟩
    simp only [map_sub, map_mul, eval_C, eval_X, Pi.smul_apply, smul_eq_mul]
    ring

/-! ## Formula (18): growth of the normal valuation -/

theorem eq_18_growth_proof {d N : ℕ} (V : ℕ → ℕ) (hV : ∀ j, V (j + 1) = d * V j + N * (d - 1))
    (b j : ℕ) : (d ^ b) ^ j * V 0 ≤ V (b * j) := by
  have key : ∀ k, d ^ k * V 0 ≤ V k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hV, pow_succ]
      calc d ^ k * d * V 0 = d * (d ^ k * V 0) := by ring
        _ ≤ d * V k := Nat.mul_le_mul_left d ih
        _ ≤ d * V k + N * (d - 1) := Nat.le_add_right _ _
  rw [← pow_mul]
  exact key (b * j)

end DMLPoly
