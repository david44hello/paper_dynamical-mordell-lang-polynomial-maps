-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DMLPoly.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-! # Section 3.2 and formula (14): orders of homogeneous forms evaluated on power series -/

@[expose] public section

namespace DMLPoly
open MvPolynomial

/-- A form of degree `d` scales by `c ^ d` when every argument is multiplied by `c`. -/
theorem aeval_mul_of_isHomogeneous {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {φ : MvPolynomial σ R} {d : ℕ} (hφ : φ.IsHomogeneous d) (c : S)
    (z : σ → S) : aeval (fun i => c * z i) φ = c ^ d * aeval z φ := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [hφ.degree_eq_sum_deg_support hs]
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

/-- The constant coefficient of `φ(y)` is `φ` evaluated at the constant coefficients of `y`. -/
theorem constantCoeff_aeval {σ k : Type*} [Field k] (φ : MvPolynomial σ k)
    (y : σ → PowerSeries k) :
    PowerSeries.constantCoeff (aeval y φ) = eval (fun i => PowerSeries.constantCoeff (y i)) φ := by
  induction φ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- A power series with nonzero constant coefficient has order `0`. -/
theorem order_eq_zero_of_constantCoeff_ne_zero {k : Type*} [Field k] {φ : PowerSeries k}
    (h : PowerSeries.constantCoeff φ ≠ 0) : φ.order = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  have := PowerSeries.order_le (φ := φ) 0 (by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply])
  simpa using this

/-- A power series of order `0` has nonzero constant coefficient. -/
theorem constantCoeff_ne_zero_of_order_eq_zero {k : Type*} [Field k] {φ : PowerSeries k}
    (h : φ.order = 0) : PowerSeries.constantCoeff φ ≠ 0 := by
  have hφ : φ ≠ 0 := by
    rintro rfl
    simp at h
  have := PowerSeries.coeff_order hφ
  rw [h] at this
  simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using this

theorem sec3_2_order_of_forms_proof {k : Type*} [Field k] {n d : ℕ}
    (F : Fin n → MvPolynomial (Fin n) k) (hF : ∀ i, (F i).IsHomogeneous d)
    (hzero : ∀ z : Fin n → k, (∀ i, eval z (F i) = 0) → z = 0)
    (y : Fin n → PowerSeries k) (hy : y ≠ 0) :
    ⨅ i, (aeval y (F i)).order = (d : ℕ∞) * ⨅ i, (y i).order := by
  obtain ⟨i0, hi0⟩ : ∃ i, y i ≠ 0 := by
    by_contra h
    push Not at h
    exact hy (funext h)
  have : Nonempty (Fin n) := ⟨i0⟩
  obtain ⟨i1, hi1⟩ := ciInf_mem fun i => (y i).order
  simp only at hi1
  set m := ⨅ i, (y i).order with hm
  have hm_top : m ≠ ⊤ :=
    ne_top_of_le_ne_top (PowerSeries.order_eq_top.not.mpr hi0) (iInf_le _ i0)
  set m0 := m.toNat with hm0
  have hm_cast : (m0 : ℕ∞) = m := ENat.natCast_toNat hm_top
  have hdvd : ∀ i, (PowerSeries.X : PowerSeries k) ^ m0 ∣ y i := fun i =>
    PowerSeries.X_pow_dvd_iff.mpr fun j hj => PowerSeries.coeff_of_lt_order j
      (lt_of_lt_of_le (b := m) (by rw [← hm_cast]; exact_mod_cast hj) (iInf_le _ i))
  choose z hz using hdvd
  have hyz : y = fun i => PowerSeries.X ^ m0 * z i := funext hz
  have hz1 : (z i1).order = 0 := by
    have h1 : (y i1).order = (m0 : ℕ∞) + (z i1).order := by
      rw [hz i1, PowerSeries.order_mul, PowerSeries.order_X_pow]
    rw [hi1, ← hm_cast] at h1
    cases h : (z i1).order with
    | top => rw [h] at h1; simp at h1
    | coe a =>
      rw [h] at h1
      norm_cast at h1 ⊢
      omega
  obtain ⟨i2, hi2⟩ : ∃ i, eval (fun l => PowerSeries.constantCoeff (z l)) (F i) ≠ 0 := by
    by_contra h
    push Not at h
    exact constantCoeff_ne_zero_of_order_eq_zero hz1 (congrFun (hzero _ h) i1)
  have horder : ∀ i, (aeval y (F i)).order = ((m0 * d : ℕ) : ℕ∞) + (aeval z (F i)).order := by
    intro i
    rw [hyz, aeval_mul_of_isHomogeneous (hF i), ← pow_mul, PowerSeries.order_mul,
      PowerSeries.order_X_pow]
  have hlhs : ⨅ i, (aeval y (F i)).order = ((m0 * d : ℕ) : ℕ∞) := by
    refine le_antisymm (iInf_le_of_le i2 ?_) (le_iInf fun i => ?_)
    · rw [horder, order_eq_zero_of_constantCoeff_ne_zero
        (by rwa [constantCoeff_aeval]), add_zero]
    · rw [horder]
      exact le_self_add
  rw [hlhs, ← hm_cast]
  push_cast
  ring

set_option linter.unusedVariables false in
theorem eq_14_proof {k : Type*} [Field k] {n d : ℕ} (N : ℕ) (hd : 1 ≤ d)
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
        (d : ℕ∞) * U.order + ((N * (d - 1) : ℕ) : ℕ∞) := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · rw [map_add, constantCoeff_aeval, map_sum, add_eq_left]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : d - j ≠ 0 := by
      have := Finset.mem_range.mp hj
      omega
    rw [map_mul, map_pow, hU, zero_pow hj', mul_zero]
  · by_contra h
    push Not at h
    obtain ⟨i, hi⟩ := hY
    exact hi (congrFun (hzero _ h) i)
  · rw [PowerSeries.order_mul, PowerSeries.order_X_pow, PowerSeries.order_pow, nsmul_eq_mul,
      add_comm]
end DMLPoly
