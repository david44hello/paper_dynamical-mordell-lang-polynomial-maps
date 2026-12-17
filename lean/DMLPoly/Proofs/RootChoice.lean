-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DMLPoly.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic.Ring

/-!
# Choosing the numerator with a prescribed denominator

Start with a primitive root x. The two quotients x/y and x⁻¹/y together detect
the full orders of x² and y². Use the Chinese remainder theorem to choose between
the two signs independently on relatively prime factors of the least common
multiple of the two quotient orders.
-/

public section

namespace DMLPoly

private theorem inv_ord (x : ℂ) : orderOf x⁻¹ = orderOf x :=
  orderOf_eq_orderOf_iff.mpr fun _ ↦ by simp [inv_pow]

private theorem ord_div (x y : ℂ) :
    orderOf (x / y) ∣ Nat.lcm (orderOf x) (orderOf y) := by
  simpa only [div_eq_mul_inv, inv_ord] using (Commute.all x y⁻¹).orderOf_mul_dvd_lcm

private theorem ord_ne {x : ℂ} (hx : 0 < orderOf x) : x ≠ 0 := by
  rintro rfl
  simp at hx

private theorem div_both {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) {t : ℕ}
    (hp : orderOf (x / y) ∣ t) (hm : orderOf (x⁻¹ / y) ∣ t) :
    Nat.lcm (orderOf x) (orderOf y) ∣ 2 * t := by
  have h1 := orderOf_dvd_iff_pow_eq_one.mp hp
  have h2 := orderOf_dvd_iff_pow_eq_one.mp hm
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hy)] at h1
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hy), inv_pow] at h2
  rw [Nat.lcm_dvd_iff, orderOf_dvd_iff_pow_eq_one, orderOf_dvd_iff_pow_eq_one,
    mul_comm 2 t, pow_mul, pow_mul, h1]
  have hsq : (y ^ t) ^ 2 = 1 := by
    calc
      _ = x ^ t * (x ^ t)⁻¹ := by rw [sq, h2, h1]
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hx)
  exact ⟨hsq, hsq⟩

private theorem pow_mod_eq {x : ℂ} {n a b : ℕ} (hx : x ^ n = 1)
    (h : a ≡ b [MOD n]) : x ^ a = x ^ b := by
  have hm := h.of_dvd (orderOf_dvd_of_pow_eq_one hx)
  rw [← pow_mod_orderOf x a, ← pow_mod_orderOf x b, show a % orderOf x = b % orderOf x from hm]

private theorem choose_signs {x : ℂ} (hx : x ≠ 0) {A B : ℕ} (hc : A.Coprime B)
    (h : orderOf x ∣ 2 * (A * B)) :
    ∃ z : ℂ, orderOf z = orderOf x ∧ z ^ B = x ^ B ∧ z ^ A = (x⁻¹) ^ A := by
  obtain ⟨c, hcA, hcB⟩ := Nat.chineseRemainder hc 0 1
  let z := x / (x ^ 2) ^ c
  have hp : (x ^ 2) ^ (A * B) = 1 := by
    rw [← pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp h
  have hB : z ^ B = x ^ B := by
    have he := pow_mod_eq (x := (x ^ 2) ^ B) (by rw [← pow_mul, mul_comm B A, hp]) hcA
    unfold z
    rw [div_pow, ← pow_mul, mul_comm c B, pow_mul, he, pow_zero, div_one]
  have hA : z ^ A = (x⁻¹) ^ A := by
    have he := pow_mod_eq (x := (x ^ 2) ^ A) (by rw [← pow_mul, hp]) hcB
    unfold z
    rw [div_pow, ← pow_mul, mul_comm c A, pow_mul, he, pow_one, ← pow_mul, mul_comm 2 A,
      pow_mul, inv_pow, sq, ← div_div, div_self (pow_ne_zero _ hx), one_div]
  refine ⟨z, Nat.dvd_antisymm ?_ ?_, hB, hA⟩
  · rw [orderOf_dvd_iff_pow_eq_one]
    unfold z
    rw [div_pow, pow_orderOf_eq_one, ← pow_mul, ← pow_mul,
      show 2 * (c * orderOf x) = orderOf x * (2 * c) by ring, pow_mul,
      pow_orderOf_eq_one, one_pow, div_one]
  · have h₁ : orderOf x ∣ B * orderOf z := by
      rw [orderOf_dvd_iff_pow_eq_one, pow_mul, ← hB, ← pow_mul, mul_comm, pow_mul,
        pow_orderOf_eq_one, one_pow]
    have h₂ : orderOf x ∣ A * orderOf z := by
      rw [← inv_ord x, orderOf_dvd_iff_pow_eq_one, pow_mul, ← hA, ← pow_mul, mul_comm,
        pow_mul, pow_orderOf_eq_one, one_pow]
    have ht := Nat.dvd_gcd h₂ h₁
    rwa [Nat.gcd_mul_right, hc.gcd_eq_one, one_mul] at ht


private theorem capture_ord {x y z : ℂ} {A B : ℕ} (hc : A.Coprime B)
    (hA : A ∣ orderOf (x / y)) (hB : z ^ B = x ^ B) : A ∣ orderOf (z / y) := by
  apply hc.dvd_of_dvd_mul_left
  apply hA.trans
  rw [orderOf_dvd_iff_pow_eq_one, pow_mul, div_pow, ← hB, ← div_pow, ← pow_mul,
    mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]

private theorem build_root {x y : ℂ} (hx : 0 < orderOf x) (hy : 0 < orderOf y) :
    ∃ z : ℂ, orderOf z = orderOf x ∧
      Nat.lcm (orderOf x) (orderOf y) ∣ 2 * orderOf (z / y) := by
  let p := orderOf (x / y)
  let q := orderOf (x⁻¹ / y)
  let A := Nat.factorizationLCMLeft p q
  let B := Nat.factorizationLCMRight p q
  have hp : 0 < p := Nat.pos_of_dvd_of_pos (ord_div _ _) (Nat.lcm_pos hx hy)
  have hq : 0 < q := Nat.pos_of_dvd_of_pos (ord_div _ _)
    (Nat.lcm_pos (by rwa [inv_ord]) hy)
  have hAB : A * B = Nat.lcm p q :=
    Nat.factorizationLCMLeft_mul_factorizationLCMRight hp.ne' hq.ne'
  have hc : A.Coprime B := Nat.coprime_factorizationLCMLeft_factorizationLCMRight p q
  have hdiv : Nat.lcm (orderOf x) (orderOf y) ∣ 2 * (A * B) :=
    div_both (ord_ne hx) (ord_ne hy)
      (hAB.symm ▸ Nat.dvd_lcm_left p q) (hAB.symm ▸ Nat.dvd_lcm_right p q)
  obtain ⟨z, hz, hB, hA⟩ := choose_signs (ord_ne hx) hc
    ((Nat.dvd_lcm_left _ _).trans hdiv)
  have h₁ := capture_ord hc (Nat.factorizationLCMLeft_dvd_left p q) hB
  have h₂ := capture_ord hc.symm (Nat.factorizationLCMRight_dvd_right p q) hA
  exact ⟨z, hz, hdiv.trans (Nat.mul_dvd_mul_left 2 (hc.mul_dvd_of_dvd_of_dvd h₁ h₂))⟩

private theorem full_or_half {r N : ℕ} (hN : 0 < N) (h : r ∣ N) (h' : N ∣ 2 * r) :
    r = N ∨ 2 * r = N := by
  have hr := Nat.pos_of_dvd_of_pos h hN
  obtain ⟨k, hk⟩ := h
  rw [hk, mul_comm 2, Nat.mul_dvd_mul_iff_left hr] at h'
  have hkpos : 0 < k := Nat.pos_of_dvd_of_pos h' (by decide)
  have hkle := Nat.le_of_dvd (by decide) h'
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl <;> simp [hk, mul_comm]

private theorem two_lcm {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    padicValNat 2 (Nat.lcm a b) = max (padicValNat 2 a) (padicValNat 2 b) := by
  simp only [← Nat.factorization_def _ Nat.prime_two, Nat.factorization_lcm ha.ne' hb.ne']
  rfl

private theorem loss_condition {x y : ℂ} (hx : 0 < orderOf x) (hy : 0 < orderOf y)
    (hloss : 2 * orderOf (x / y) = Nat.lcm (orderOf x) (orderOf y)) :
    padicValNat 2 (orderOf x) = padicValNat 2 (orderOf y) ∧
    padicValNat 2 (orderOf x) ≠ 0 := by
  have hr := Nat.pos_of_dvd_of_pos (ord_div x y) (Nat.lcm_pos hx hy)
  have h₁ : orderOf x ∣ Nat.lcm (orderOf (x / y)) (orderOf y) := by
    simpa only [div_mul_cancel₀ _ (ord_ne hy)] using
      (Commute.all (x / y) y).orderOf_mul_dvd_lcm
  have h₂ : orderOf y ∣ Nat.lcm (orderOf (x / y)) (orderOf x) := by
    have hd := (Commute.all (x / y)⁻¹ x).orderOf_mul_dvd_lcm
    rw [inv_ord, inv_div, div_mul_cancel₀ _ (ord_ne hx)] at hd
    exact hd
  have hle {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a ∣ b) :
      padicValNat 2 a ≤ padicValNat 2 b := by
    rw [← Nat.factorization_def _ Nat.prime_two, ← Nat.factorization_def _ Nat.prime_two]
    exact (Nat.factorization_le_iff_dvd ha.ne' hb.ne').mpr h 2
  have h₃ := hle hx (Nat.lcm_pos hr hy) h₁
  have h₄ := hle hy (Nat.lcm_pos hr hx) h₂
  rw [two_lcm hr hy] at h₃
  rw [two_lcm hr hx] at h₄
  have h₅ := congrArg (padicValNat 2) hloss
  rw [padicValNat.mul (by decide) hr.ne', padicValNat.self (by decide), two_lcm hx hy] at h₅
  omega

/-- The choice of roots in §5.2, including the restriction on a possible loss of two. -/
theorem sec5_2_choice_of_roots_proof {L M : ℕ} (hL : 0 < L) (hM : 0 < M) {η : ℂ}
    (hη : orderOf η = L) :
    ∃ ζ : ℂ, orderOf ζ = M ∧
      (orderOf (ζ / η) = Nat.lcm M L ∨ 2 * orderOf (ζ / η) = Nat.lcm M L) ∧
      (padicValNat 2 M ≠ padicValNat 2 L ∨ padicValNat 2 M = 0 →
        orderOf (ζ / η) = Nat.lcm M L) := by
  let x := Complex.exp (2 * Real.pi * Complex.I / M)
  have hx : orderOf x = M := (Complex.isPrimitiveRoot_exp M hM.ne').eq_orderOf.symm
  obtain ⟨z, hz, hd⟩ := build_root (show 0 < orderOf x by rwa [hx])
    (show 0 < orderOf η by rwa [hη])
  rw [hx] at hz
  rw [hx, hη] at hd
  have hu := ord_div z η
  rw [hz, hη] at hu
  have h := full_or_half (Nat.lcm_pos hM hL) hu hd
  refine ⟨z, hz, h, fun hc ↦ ?_⟩
  rcases h with h | h
  · exact h
  rw [← hz, ← hη] at h hc
  obtain ⟨he, hn⟩ := loss_condition (by rwa [hz]) (by rwa [hη]) h
  exact (hc.elim (fun hne ↦ hne he) hn).elim


private theorem pow_ord_pos {d a : ℕ} (hd : 2 ≤ d) (ha : 1 ≤ a) : 0 < d ^ a - 1 :=
  Nat.sub_pos_of_lt (one_lt_pow' hd (by omega : a ≠ 0))

private theorem pow_ord_dvd {a b : ℕ} (d : ℕ) (h : a ∣ b) : d ^ a - 1 ∣ d ^ b - 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.pow_sub_one_mod_pow_sub_one, Nat.mod_eq_zero_of_dvd h,
    pow_zero, Nat.sub_self]

/-- Reduction of the exponent proves the needed consequence of (24), even for a = 1. -/
private theorem twice_dvd_period {d a r : ℕ} (hd : 2 ≤ d) (ha : 1 ≤ a)
    (h : d ^ a - 1 ∣ 2 * (d ^ r - 1)) : a ∣ r := by
  have he : d ^ r - 1 ≡ d ^ (r % a) - 1 [MOD d ^ a - 1] := by
    unfold Nat.ModEq
    rw [← Nat.pow_sub_one_mod_pow_sub_one d a r, Nat.mod_mod]
  have hdiv := ((he.mul_left 2).dvd_iff (dvd_refl _)).mp h
  have hlt := Nat.mod_lt r ha
  by_contra hne
  have hp : 0 < d ^ (r % a) - 1 :=
    pow_ord_pos hd (Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hne))
  have hle := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 2) hp) hdiv
  have hcmp : d ^ (r % a) * 2 ≤ d ^ a := calc
    _ ≤ d ^ (r % a) * d := Nat.mul_le_mul_left _ hd
    _ = d ^ (r % a + 1) := (pow_succ _ _).symm
    _ ≤ d ^ a := Nat.pow_le_pow_right (by omega) hlt
  omega

private theorem periodic_iff {d : ℕ} (hd : 2 ≤ d) {z : ℂ} (hz : 0 < orderOf z) (r : ℕ) :
    Function.IsPeriodicPt (powMap d) r z ↔ orderOf z ∣ d ^ r - 1 := by
  have hi : (powMap d)^[r] z = z ^ (d ^ r) := by
    induction r with
    | zero => simp
    | succ r ih => rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul]; rfl
  change (powMap d)^[r] z = z ↔ _
  rw [hi, orderOf_dvd_iff_pow_eq_one]
  have hp : 1 ≤ d ^ r := Nat.one_le_pow _ _ (by omega)
  have hm : z ^ (d ^ r - 1) * z = z ^ (d ^ r) := by
    rw [← pow_succ, Nat.sub_add_cancel hp]
  exact ⟨fun h ↦ mul_right_cancel₀ (ord_ne hz) (hm.trans (h.trans (one_mul z).symm)),
    fun h ↦ by rw [← hm, h, one_mul]⟩

private theorem period_of_dvd {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) {z : ℂ}
    (hu : orderOf z ∣ d ^ s - 1) (hl : ∀ r : ℕ, orderOf z ∣ d ^ r - 1 → s ∣ r) :
    Function.minimalPeriod (powMap d) z = s := by
  have hz := Nat.pos_of_dvd_of_pos hu (pow_ord_pos hd hs)
  exact Nat.dvd_antisymm ((periodic_iff hd hz s).mpr hu).minimalPeriod_dvd
    (hl _ ((periodic_iff hd hz _).mp (Function.isPeriodicPt_minimalPeriod _ _)))

private theorem choose_bounds {M : ℕ} (hM : 0 < M) {η : ℂ} (hη : 0 < orderOf η) :
    ∃ ζ : ℂ, orderOf ζ = M ∧ orderOf (ζ / η) ∣ Nat.lcm M (orderOf η) ∧
      Nat.lcm M (orderOf η) ∣ 2 * orderOf (ζ / η) := by
  obtain ⟨ζ, hz, h, _⟩ := sec5_2_choice_of_roots_proof hη hM rfl
  have hu := ord_div ζ η
  rw [hz] at hu
  refine ⟨ζ, hz, hu, ?_⟩
  rcases h with h|h
  · rw [h]; exact Nat.dvd_mul_left _ _
  · exact dvd_of_eq h.symm

/-- Combining two prescribed periods by the quotient of roots. -/
theorem sec5_2_ratio_period_proof {d a a' : ℕ} (hd : 2 ≤ d) (ha : 1 ≤ a) (ha' : 1 ≤ a') {η : ℂ}
    (hη : orderOf η = d ^ a' - 1) :
    ∃ ζ : ℂ, orderOf ζ = d ^ a - 1 ∧
      Function.minimalPeriod (powMap d) (ζ / η) = Nat.lcm a a' := by
  obtain ⟨ζ, hz, hu, hl⟩ := choose_bounds (pow_ord_pos hd ha)
    (show 0 < orderOf η by rw [hη]; exact pow_ord_pos hd ha')
  rw [hη] at hu hl
  refine ⟨ζ, hz, period_of_dvd hd (Nat.lcm_pos ha ha') ?_ ?_⟩
  · exact hu.trans (Nat.lcm_dvd (pow_ord_dvd d (Nat.dvd_lcm_left _ _))
      (pow_ord_dvd d (Nat.dvd_lcm_right _ _)))
  · intro r hr
    have h := Nat.lcm_dvd_iff.mp (hl.trans (Nat.mul_dvd_mul_left 2 hr))
    exact Nat.lcm_dvd (twice_dvd_period hd ha h.1) (twice_dvd_period hd ha' h.2)

/-- The denominator may have any order dividing the desired numerator order. -/
theorem sec5_2_ratio_period_general_proof {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) {η : ℂ}
    (hη0 : 0 < orderOf η) (hη : orderOf η ∣ d ^ s - 1) :
    ∃ ζ : ℂ, orderOf ζ = d ^ s - 1 ∧ Function.minimalPeriod (powMap d) (ζ / η) = s := by
  obtain ⟨ζ, hz, hu, hl⟩ := choose_bounds (pow_ord_pos hd hs) hη0
  rw [Nat.lcm_eq_left hη] at hu hl
  exact ⟨ζ, hz, period_of_dvd hd hs hu fun r hr ↦
    twice_dvd_period hd hs (hl.trans (Nat.mul_dvd_mul_left 2 hr))⟩

end DMLPoly
