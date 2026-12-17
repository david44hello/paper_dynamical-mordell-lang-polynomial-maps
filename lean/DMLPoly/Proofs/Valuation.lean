-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DMLPoly.Defs
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean

/-! # Lemma 2.1 and formula (7): the critical orbit and the size of cycles of `z ↦ z^d + c` -/

@[expose] public section

namespace DMLPoly
open MvPolynomial

/-! ## `0` is not periodic when `c` is transcendental -/

/-- The polynomials `Q_j ∈ ℚ[X]` with `P_c^[j](0) = Q_j(c)`: `Q_0 = 0`, `Q_{j+1} = Q_j^d + X`. -/
noncomputable def critPoly (d : ℕ) : ℕ → Polynomial ℚ
  | 0 => 0
  | j + 1 => critPoly d j ^ d + Polynomial.X

theorem critPoly_aeval {K : Type*} [Field K] [CharZero K] (d : ℕ) (c : K) (j : ℕ) :
    (unicrit d c)^[j] 0 = Polynomial.aeval c (critPoly d j) := by
  induction j with
  | zero => simp [critPoly]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [critPoly, unicrit]

theorem critPoly_natDegree {d : ℕ} (hd : 2 ≤ d) (j : ℕ) :
    (critPoly d (j + 1)).natDegree = d ^ j := by
  induction j with
  | zero => simp [critPoly, zero_pow (show d ≠ 0 by omega)]
  | succ j ih =>
    have hpow : (critPoly d (j + 1) ^ d).natDegree = d ^ (j + 1) := by
      rw [Polynomial.natDegree_pow, ih, pow_succ, mul_comm]
    have hlt : (Polynomial.X : Polynomial ℚ).natDegree < (critPoly d (j + 1) ^ d).natDegree := by
      rw [hpow, Polynomial.natDegree_X]
      exact Nat.one_lt_pow (by omega) (by omega)
    show (critPoly d (j + 1) ^ d + Polynomial.X).natDegree = d ^ (j + 1)
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hpow]

theorem lemma_2_1_zero_not_periodic_proof {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (hd : 2 ≤ d) {c : K} (hc : Transcendental ℚ c) {b : ℕ} (hb : 1 ≤ b) :
    (unicrit d c)^[b] 0 ≠ 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
  rw [critPoly_aeval]
  intro h
  apply hc
  refine ⟨critPoly d (j + 1), ?_, h⟩
  intro h0
  have hdeg := critPoly_natDegree hd j
  rw [h0, Polynomial.natDegree_zero] at hdeg
  exact (pow_pos (show 0 < d by omega) j).ne' hdeg.symm

/-! ## Absolute values of cycle points -/

section Nonarch

variable {K : Type*} [Field K] (v : AbsoluteValue K ℝ)

/-- The strict ultrametric property. -/
theorem absVal_add_eq_max (hv : IsNonarchimedean v) {a b : K} (h : v a ≠ v b) :
    v (a + b) = max (v a) (v b) :=
  hv.add_eq_max_of_ne (fun y => v.map_neg y) h

/-- In the escape region `|w|^d > |c|` the map increases `|·|` and stays in the region. -/
theorem unicrit_escape (hv : IsNonarchimedean v) {d : ℕ} (hd : 2 ≤ d) {c w : K}
    (hc : 1 < v c) (hw : v c < v w ^ d) :
    v w < v (unicrit d c w) ∧ v c < v (unicrit d c w) ^ d := by
  have hw1 : 1 < v w := by
    by_contra h
    have : v w ^ d ≤ 1 := pow_le_one₀ (v.nonneg w) (not_lt.mp h)
    linarith
  have hP : v (unicrit d c w) = v w ^ d := by
    unfold unicrit
    rw [absVal_add_eq_max v hv (by rw [map_pow]; exact hw.ne'), map_pow, max_eq_left hw.le]
  have hlt : v w < v w ^ d := lt_self_pow₀ hw1 (by omega)
  refine ⟨by rw [hP]; exact hlt, ?_⟩
  rw [hP]
  calc v c < v w ^ d := hw
    _ < (v w ^ d) ^ d := pow_lt_pow_left₀ hlt (v.nonneg w) (by omega)

theorem unicrit_iterate_escape (hv : IsNonarchimedean v) {d : ℕ} (hd : 2 ≤ d) {c w : K}
    (hc : 1 < v c) (hw : v c < v w ^ d) (k : ℕ) :
    v w ≤ v ((unicrit d c)^[k] w) ∧ v c < v ((unicrit d c)^[k] w) ^ d := by
  induction k with
  | zero => exact ⟨le_rfl, hw⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := unicrit_escape v hv hd hc ih.2
    exact ⟨ih.1.trans h1.le, h2⟩

theorem lemma_2_1_cycle_abs_proof {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hv : IsNonarchimedean v) {d : ℕ} (hd : 2 ≤ d) {c : K} (hc : 1 < v c) {z : K} {b : ℕ}
    (hb : 1 ≤ b) (hz : (unicrit d c)^[b] z = z) : v z ^ d = v c := by
  obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
  rcases lt_trichotomy (v z ^ d) (v c) with h | h | h
  · exfalso
    have hPz : v c < v (unicrit d c z) ^ d := by
      have hval : v (unicrit d c z) = v c := by
        unfold unicrit
        rw [absVal_add_eq_max v hv (by rw [map_pow]; exact h.ne), map_pow, max_eq_right h.le]
      rw [hval]
      exact lt_self_pow₀ hc (by omega)
    have hesc := (unicrit_iterate_escape v hv hd hc hPz j).2
    have hback : (unicrit d c)^[j] (unicrit d c z) = z := by
      rw [← Function.iterate_succ_apply]; exact hz
    rw [hback] at hesc
    linarith
  · exact h
  · exfalso
    have h1 := unicrit_iterate_escape v hv hd hc h j
    have h2 := (unicrit_escape v hv hd hc h1.2).1
    have hback : unicrit d c ((unicrit d c)^[j] z) = z := by
      rw [← Function.iterate_succ_apply' (unicrit d c) j z]; exact hz
    rw [hback] at h2
    linarith [h1.1]

theorem eq_7_proof {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    {d : ℕ} (hd : 2 ≤ d) (hdv : v (d : K) = 1) {c : K} (hc : 1 < v c) {z : K} {b : ℕ}
    (hb : 1 ≤ b) (hz : (unicrit d c)^[b] z = z) :
    v (∏ j ∈ Finset.range b, ((d : K) * ((unicrit d c)^[j] z) ^ (d - 1))) ^ d =
      v c ^ (b * (d - 1)) := by
  have hper : ∀ j, (unicrit d c)^[b] ((unicrit d c)^[j] z) = (unicrit d c)^[j] z := by
    intro j
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hz]
  have habs : ∀ j, v ((unicrit d c)^[j] z) ^ d = v c := fun j =>
    lemma_2_1_cycle_abs_proof v hv hd hc hb (hper j)
  have hterm : ∀ j ∈ Finset.range b,
      v ((d : K) * ((unicrit d c)^[j] z) ^ (d - 1)) ^ d = v c ^ (d - 1) := by
    intro j _
    rw [map_mul, hdv, one_mul, map_pow, ← pow_mul, mul_comm (d - 1) d, pow_mul, habs]
  rw [map_prod, ← Finset.prod_pow, Finset.prod_congr rfl hterm, Finset.prod_const,
    Finset.card_range, ← pow_mul, mul_comm]

end Nonarch

end DMLPoly
