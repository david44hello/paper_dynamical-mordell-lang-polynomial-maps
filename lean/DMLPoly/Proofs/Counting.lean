-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DMLPoly.Defs
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.SetTheory.Cardinal.NatCard

/-! # Counting fixed points of powering and points of exact period (§5.1, formula (25)) -/

@[expose] public section

namespace DMLPoly
open MvPolynomial

/-- Adding the origin to the nonzero solutions of a predicate that holds at `0`. -/
private theorem card_add_zero {α : Type*} [Zero α] (P : α → Prop) (hP : P 0)
    (hfin : Finite {x : α // P x ∧ x ≠ 0}) :
    Nat.card {x : α // P x} = Nat.card {x : α // P x ∧ x ≠ 0} + 1 := by
  let f : Option {x : α // P x ∧ x ≠ 0} → {x : α // P x}
    | none => ⟨0, hP⟩
    | some x => ⟨x.val, x.property.1⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro (_ | x) (_ | y) h
      · rfl
      · exact (y.property.2 (congrArg Subtype.val h).symm).elim
      · exact (x.property.2 (congrArg Subtype.val h)).elim
      · exact congrArg some (Subtype.ext (congrArg (fun v : {x // P x} ↦ v.val) h))
    · rintro ⟨x, hx⟩
      by_cases h : x = 0
      · exact ⟨none, Subtype.ext h.symm⟩
      · exact ⟨some ⟨x, hx, h⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Finite.card_option]

/-- The nonzero solutions of `z^D = z` in `ℂ` are the `(D - 1)`-th roots of unity. -/
private theorem card_pow_eq_self_ne_zero {D : ℕ} (hD : 2 ≤ D) :
    Nat.card {z : ℂ // z ^ D = z ∧ z ≠ 0} = D - 1 := by
  have hp : 0 < D - 1 := by omega
  let : NeZero (D - 1) := ⟨hp.ne'⟩
  have h (x : ℂ) : x ∈ Polynomial.nthRoots (D - 1) (1 : ℂ) ↔ x ^ D = x ∧ x ≠ 0 := by
    rw [Polynomial.mem_nthRoots hp, ← pow_sub_one_mul (by omega : D ≠ 0)]
    constructor
    · intro he
      refine ⟨by rw [he, one_mul], ?_⟩
      rintro rfl
      rw [zero_pow hp.ne'] at he
      exact zero_ne_one he
    · rintro ⟨h₁, h₂⟩
      exact mul_right_cancel₀ h₂ (h₁.trans (one_mul x).symm)
  let e : rootsOfUnity (D - 1) ℂ ≃ {z : ℂ // z ^ D = z ∧ z ≠ 0} :=
    (rootsOfUnityEquivNthRoots ℂ (D - 1)).trans (Equiv.subtypeEquivRight h)
  exact (Nat.card_congr e).symm.trans (Complex.card_rootsOfUnity _)

/-- For `D ≥ 2` the equation `z^D = z` has exactly `D` solutions in `ℂ`: `0` and the
`(D - 1)`-th roots of unity. -/
theorem card_pow_eq_self {D : ℕ} (hD : 2 ≤ D) : Nat.card {z : ℂ // z ^ D = z} = D := by
  have hs : Finite {z : ℂ // z ^ D = z ∧ z ≠ 0} :=
    Nat.finite_of_card_ne_zero (by rw [card_pow_eq_self_ne_zero hD]; omega)
  rw [card_add_zero (fun x : ℂ ↦ x ^ D = x) (zero_pow (by omega : D ≠ 0)) hs,
    card_pow_eq_self_ne_zero hD]
  omega

/-- The tuples fixed by coordinatewise `z ↦ z^D` are the product of the coordinate solutions. -/
theorem card_tuples_pow_eq_self (n : ℕ) {D : ℕ} (hD : 2 ≤ D) :
    Nat.card {x : Fin n → ℂ // ∀ i, x i ^ D = x i} = D ^ n := by
  let e : {x : Fin n → ℂ // ∀ i, x i ^ D = x i} ≃ (Fin n → {z : ℂ // z ^ D = z}) :=
    Equiv.subtypePiEquivPi (β := fun _ : Fin n ↦ ℂ) (p := fun _ z ↦ z ^ D = z)
  rw [Nat.card_congr e, Nat.card_fun, card_pow_eq_self hD, Nat.card_fin]

/-- Simplicity of a fixed point `z` of `z ↦ z^(d^r)`: the multiplier is not `1`. At `z = 0`
the value is `-1`; otherwise `z^(d^r - 1) = 1` and the value is `d^r - 1 ≠ 0`. -/
theorem pow_eq_self_simple {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) {z : ℂ}
    (hz : z ^ (d ^ r) = z) : (d : ℂ) ^ r * z ^ (d ^ r - 1) - 1 ≠ 0 := by
  have hD : 2 ≤ d ^ r := le_trans hd (Nat.le_self_pow (by omega) d)
  by_cases h0 : z = 0
  · subst h0
    rw [zero_pow (by omega : d ^ r - 1 ≠ 0), mul_zero, zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  · have h1 : z ^ (d ^ r - 1) = 1 := by
      apply mul_right_cancel₀ h0
      rw [pow_sub_one_mul (by omega : d ^ r ≠ 0), hz, one_mul]
    rw [h1, mul_one, sub_ne_zero]
    exact_mod_cast (by omega : d ^ r ≠ 1)

theorem sec5_1_power_fixed_points_proof (n d r : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r) :
    Nat.card {x : Fin n → ℂ // ∀ i, x i ^ (d ^ r) = x i} = d ^ (n * r) ∧
      ∀ x : Fin n → ℂ, (∀ i, x i ^ (d ^ r) = x i) →
        ∀ i, (d : ℂ) ^ r * x i ^ (d ^ r - 1) - 1 ≠ 0 := by
  have hD : 2 ≤ d ^ r := le_trans hd (Nat.le_self_pow (by omega) d)
  refine ⟨?_, fun x hx i ↦ pow_eq_self_simple hd hr (hx i)⟩
  rw [card_tuples_pow_eq_self n hD]
  ring

/-- A fixed point of `g^b` (`b ≥ 1`) has exact period `b` or is fixed by `g^r` for a proper
divisor `r` of `b` (namely its exact period). -/
theorem fixedPoints_iterate_subset {X : Type*} (g : X → X) {b : ℕ} (hb : 1 ≤ b) :
    Function.fixedPoints (g^[b]) ⊆
      {y | Function.minimalPeriod g y = b} ∪
        ⋃ r ∈ b.properDivisors, Function.fixedPoints (g^[r]) := by
  intro y hy
  have hper : Function.IsPeriodicPt g b y := hy
  have hdvd := hper.minimalPeriod_dvd
  by_cases hm : Function.minimalPeriod g y = b
  · exact Or.inl hm
  · refine Or.inr (Set.mem_iUnion₂.mpr ⟨Function.minimalPeriod g y, ?_, ?_⟩)
    · exact Nat.mem_properDivisors.mpr
        ⟨hdvd, lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hm⟩
    · exact Function.isPeriodicPt_minimalPeriod g y

theorem eq_25_first_proof {X : Type*} (g : X → X) {b : ℕ} (hb : 1 ≤ b) (c : ℕ → ℕ)
    (hfin : ∀ r ∈ b.divisors, (Function.fixedPoints (g^[r])).Finite)
    (hc : ∀ r ∈ b.divisors, (Function.fixedPoints (g^[r])).ncard = c r) :
    (c b : ℤ) - ∑ r ∈ b.properDivisors, (c r : ℤ) ≤
      ({y | Function.minimalPeriod g y = b}.ncard : ℤ) := by
  have hbb : b ∈ b.divisors := Nat.mem_divisors_self b (by omega)
  have hprop : ∀ r ∈ b.properDivisors, r ∈ b.divisors :=
    fun r hr ↦ Nat.properDivisors_subset_divisors hr
  set S : Set X := {y | Function.minimalPeriod g y = b} with hS
  set U : Set X := ⋃ r ∈ b.properDivisors, Function.fixedPoints (g^[r]) with hU
  have hSfin : S.Finite := (hfin b hbb).subset fun y hy ↦ by
    have h := Function.isPeriodicPt_minimalPeriod g y
    rw [show Function.minimalPeriod g y = b from hy] at h
    exact h
  have hUfin : U.Finite :=
    b.properDivisors.finite_toSet.biUnion fun r hr ↦ hfin r (hprop r hr)
  have h1 : c b ≤ (S ∪ U).ncard := by
    rw [← hc b hbb]
    exact Set.ncard_le_ncard (fixedPoints_iterate_subset g hb) (hSfin.union hUfin)
  have h2 : (S ∪ U).ncard ≤ S.ncard + ∑ r ∈ b.properDivisors, c r := by
    calc (S ∪ U).ncard ≤ S.ncard + U.ncard := Set.ncard_union_le S U
      _ ≤ S.ncard + ∑ r ∈ b.properDivisors, (Function.fixedPoints (g^[r])).ncard := by
          gcongr
          exact Finset.set_ncard_biUnion_le _ _
      _ = S.ncard + ∑ r ∈ b.properDivisors, c r := by
          rw [Finset.sum_congr rfl fun r hr ↦ hc r (hprop r hr)]
  have h3 : (c b : ℤ) ≤ (S.ncard : ℤ) + ∑ r ∈ b.properDivisors, (c r : ℤ) := by
    exact_mod_cast h1.trans h2
  linarith

end DMLPoly
