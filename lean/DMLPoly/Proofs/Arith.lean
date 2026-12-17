-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DMLPoly.Defs
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Nat.GCD.Basic

/-! # Arithmetic of powering maps, the numbers `M_a^*`, and the counting bounds of §5 -/

@[expose] public section

namespace DMLPoly
open MvPolynomial

/-! ## Iterates of the powering map -/

theorem powMap_iterate {M : Type*} [Monoid M] (d n : ℕ) (z : M) :
    (powMap d)^[n] z = z ^ (d ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [powMap, ← pow_mul, pow_succ]

/-- An element of finite order is fixed by `z ↦ z^m` (`m ≥ 1`) iff its order divides `m - 1`. -/
theorem pow_eq_self_iff_orderOf_dvd {M : Type*} [Monoid M] {z : M} (hz : 0 < orderOf z)
    {m : ℕ} (hm : 1 ≤ m) : z ^ m = z ↔ orderOf z ∣ m - 1 := by
  have hu : IsUnit z := (orderOf_pos_iff.mp hz).isUnit
  have hsplit : z ^ m = z ^ (m - 1) * z := by
    rw [← pow_succ]; congr 1; omega
  rw [orderOf_dvd_iff_pow_eq_one, hsplit]
  constructor
  · intro h
    apply hu.mul_right_cancel
    rw [h, one_mul]
  · intro h; rw [h, one_mul]

/-- The minimal period is `a` as soon as the periods are exactly the multiples of `a`. -/
theorem minimalPeriod_eq_of_iff {X : Type*} {f : X → X} {x : X} {a : ℕ}
    (h : ∀ n, Function.IsPeriodicPt f n x ↔ a ∣ n) : Function.minimalPeriod f x = a := by
  apply Nat.dvd_antisymm
  · exact ((h a).mpr dvd_rfl).minimalPeriod_dvd
  · exact (h _).mp (Function.isPeriodicPt_minimalPeriod f x)

/-- Points of finite order `N` have period `n` under `z ↦ z^d` iff `N ∣ d^n - 1`. -/
theorem isPeriodicPt_powMap_iff {M : Type*} [Monoid M] {d : ℕ} (hd : 1 ≤ d) {z : M}
    (hz : 0 < orderOf z) (n : ℕ) :
    Function.IsPeriodicPt (powMap d) n z ↔ orderOf z ∣ d ^ n - 1 := by
  show (powMap d)^[n] z = z ↔ _
  rw [powMap_iterate]
  exact pow_eq_self_iff_orderOf_dvd hz (Nat.one_le_pow _ _ hd)

/-! ## Divisibility `D ∣ d^r - 1` -/

/-- If `D ∣ d^a - 1` and `D ≥ d^(a-1)`, then `D ∣ d^r - 1` exactly when `a ∣ r`. -/
theorem dvd_pow_sub_one_iff_of_large {d a D : ℕ} (hd : 2 ≤ d) (ha : 1 ≤ a)
    (hD : D ∣ d ^ a - 1) (hlarge : d ^ (a - 1) ≤ D) (r : ℕ) :
    D ∣ d ^ r - 1 ↔ a ∣ r := by
  constructor
  · intro h
    have hmod : D ∣ d ^ (r % a) - 1 := by
      rw [← Nat.pow_sub_one_mod_pow_sub_one]
      exact (Nat.dvd_mod_iff hD).mpr h
    by_contra hna
    have hpos : 0 < r % a := Nat.pos_of_ne_zero (fun h0 => hna (Nat.dvd_of_mod_eq_zero h0))
    have hlt : r % a ≤ a - 1 := by have := Nat.mod_lt r (by omega : 0 < a); omega
    have h1 : d ^ (r % a) ≤ d ^ (a - 1) := Nat.pow_le_pow_right (by omega) hlt
    have h2 : d ≤ d ^ (r % a) := by
      calc d = d ^ 1 := (pow_one d).symm
        _ ≤ d ^ (r % a) := Nat.pow_le_pow_right (by omega) hpos
    have h3 := Nat.le_of_dvd (by omega) hmod
    omega
  · intro h
    exact dvd_trans hD (Nat.pow_sub_one_dvd_pow_sub_one d h)

/-! ## The numbers `M_a^*` -/

theorem two_mul_pow_pred_le {d a : ℕ} (hd : 2 ≤ d) (ha : 1 ≤ a) :
    2 * d ^ (a - 1) ≤ d ^ a := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ]
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ hd

theorem Mstar_spec (d a : ℕ) :
    (Even (d ^ a - 1) ∧ 2 * Mstar d a = d ^ a - 1) ∨
      (¬ Even (d ^ a - 1) ∧ Mstar d a = d ^ a - 1) := by
  unfold Mstar
  by_cases h : Even (d ^ a - 1)
  · left
    refine ⟨h, ?_⟩
    simp only [h, ↓reduceIte]
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp h)
  · right
    exact ⟨h, by simp only [h, ↓reduceIte]⟩

theorem Mstar_dvd (d a : ℕ) : Mstar d a ∣ d ^ a - 1 := by
  rcases Mstar_spec d a with ⟨_, h⟩ | ⟨_, h⟩
  · exact ⟨2, by rw [← h]; ring⟩
  · rw [h]

theorem Mstar_large {d a : ℕ} (hd : 2 ≤ d) (ha : 1 ≤ a) : d ^ (a - 1) ≤ Mstar d a := by
  have h1 := two_mul_pow_pred_le hd ha
  have h2 : 1 ≤ d ^ (a - 1) := Nat.one_le_pow _ _ (by omega)
  rcases Mstar_spec d a with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

theorem sec5_2_period_order_proof {K : Type*} [Field K] {d a : ℕ} {z : K} (hz0 : z ≠ 0)
    (hz : (powMap d)^[a] z = z) : z ^ (d ^ a - 1) = 1 := by
  rw [powMap_iterate] at hz
  rcases Nat.eq_zero_or_pos (d ^ a) with h0 | hpos
  · rw [h0]; simp
  · have hsplit : z ^ (d ^ a) = z ^ (d ^ a - 1) * z := by
      rw [← pow_succ]; congr 1; omega
    rw [hsplit] at hz
    have := mul_right_cancel₀ hz0 (hz.trans (one_mul z).symm)
    exact this

theorem lemma_2_1_primitive_root_period_proof {K : Type*} [CommRing K] [IsDomain K] {d a : ℕ}
    (hd : 2 ≤ d) (ha : 1 ≤ a) {ζ : K} (hζ : IsPrimitiveRoot ζ (d ^ a - 1)) :
    Function.minimalPeriod (powMap d) ζ = a := by
  have hord : orderOf ζ = d ^ a - 1 := hζ.eq_orderOf.symm
  have h1 := two_mul_pow_pred_le hd ha
  have h2 : 1 ≤ d ^ (a - 1) := Nat.one_le_pow _ _ (by omega)
  have hpos : 0 < orderOf ζ := by rw [hord]; omega
  apply minimalPeriod_eq_of_iff
  intro n
  rw [isPeriodicPt_powMap_iff (by omega) hpos, hord]
  exact dvd_pow_sub_one_iff_of_large hd ha dvd_rfl (by omega) n

theorem eq_24_proof {d a : ℕ} (hd : 2 ≤ d) (ha : 2 ≤ a) :
    ((d : ℚ) ^ a - 1) / 2 ≤ Mstar d a ∧ ((d : ℚ) ^ a - 1) / 2 > (d : ℚ) ^ (a - 1) - 1 ∧
      Mstar d a ∣ d ^ a - 1 := by
  have h1 := two_mul_pow_pred_le hd (by omega : 1 ≤ a)
  have h2 : 1 ≤ d ^ (a - 1) := Nat.one_le_pow _ _ (by omega)
  have hcast : ((d ^ a - 1 : ℕ) : ℚ) = (d : ℚ) ^ a - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
  refine ⟨?_, ?_, Mstar_dvd d a⟩
  · rcases Mstar_spec d a with ⟨_, h⟩ | ⟨_, h⟩
    · have : (2 : ℚ) * (Mstar d a : ℚ) = (d : ℚ) ^ a - 1 := by
        rw [← hcast, ← h]; push_cast; ring
      linarith
    · have : (Mstar d a : ℚ) = (d : ℚ) ^ a - 1 := by rw [← hcast, h]
      have h3 : (1 : ℚ) ≤ (d : ℚ) ^ a := by exact_mod_cast (by omega : 1 ≤ d ^ a)
      linarith
  · have h1q : (2 : ℚ) * (d : ℚ) ^ (a - 1) ≤ (d : ℚ) ^ a := by exact_mod_cast h1
    linarith

theorem sec5_2_Mstar_dvd_iff_proof {d a r : ℕ} (hd : 2 ≤ d) (ha : 1 ≤ a) (hr : 1 ≤ r) :
    Mstar d a ∣ d ^ r - 1 ↔ a ∣ r :=
  dvd_pow_sub_one_iff_of_large hd ha (Mstar_dvd d a) (Mstar_large hd ha) r

theorem sec5_2_Mstar_period_proof {K : Type*} [Field K] {d a r : ℕ} (hd : 2 ≤ d) (ha : 1 ≤ a)
    (hr : 1 ≤ r) {z : K} (hz0 : 0 < orderOf z) (hz : Mstar d a ∣ orderOf z)
    (hzr : (powMap d)^[r] z = z) : a ∣ r := by
  have hper : Function.IsPeriodicPt (powMap d) r z := hzr
  rw [isPeriodicPt_powMap_iff (by omega) hz0] at hper
  exact (sec5_2_Mstar_dvd_iff_proof hd ha hr).mp (dvd_trans hz hper)

theorem sec5_2_small_cases_proof :
    (∀ a : ℕ, 1 ≤ a → Odd (2 ^ a - 1)) ∧ (∀ z : ℂ, z ≠ 0 → z ^ 2 = z → z = 1) ∧
      Mstar 3 1 = 1 ∧ Mstar 3 2 = 4 ∧
      (∀ z : ℂ, orderOf z = 4 → Function.minimalPeriod (powMap 3) z = 2) ∧
      ∀ ζ η : ℂ, orderOf ζ = 8 → orderOf η = 2 → orderOf (ζ / η) = 8 := by
  have hM32 : Mstar 3 2 = 4 := by decide
  refine ⟨?_, ?_, by decide, hM32, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have hb : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by norm_num)
    refine ⟨2 ^ b - 1, ?_⟩
    rw [pow_succ]
    omega
  · intro z hz h
    apply mul_left_cancel₀ hz
    rw [mul_one, ← sq, h]
  · intro z hz
    have hpos : 0 < orderOf z := by rw [hz]; norm_num
    apply minimalPeriod_eq_of_iff
    intro n
    rw [isPeriodicPt_powMap_iff (by norm_num) hpos, hz, ← hM32]
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0; simp
    · exact sec5_2_Mstar_dvd_iff_proof (by norm_num) (by norm_num) hn
  · intro ζ η hζ hη
    have hη2 : η ^ 2 = 1 := by rw [← hη]; exact pow_orderOf_eq_one η
    have hη1 : η ≠ 1 := by rintro rfl; simp at hη
    have hηm : η = -1 := by
      have hηsq : η * η = 1 := by rw [← sq]; exact hη2
      rcases mul_self_eq_one_iff.mp hηsq with h | h
      · exact absurd h hη1
      · exact h
    have hζ4 : ζ ^ 4 = -1 := by
      have hsq : ζ ^ 4 * ζ ^ 4 = 1 := by
        rw [← pow_add, show 4 + 4 = orderOf ζ by rw [hζ]]; exact pow_orderOf_eq_one ζ
      have hne : ζ ^ 4 ≠ 1 := by
        intro h
        have := orderOf_dvd_of_pow_eq_one h
        rw [hζ] at this
        norm_num at this
      rcases mul_self_eq_one_iff.mp hsq with h | h
      · exact absurd h hne
      · exact h
    have hrat : ζ / η = ζ ^ 5 := by
      rw [hηm, div_neg, div_one, pow_succ, hζ4]; ring
    rw [hrat, orderOf_pow' ζ (by norm_num), hζ]
    norm_num

theorem eq_25_proof {n d b : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b) :
    (∑ r ∈ b.properDivisors, (d : ℝ) ^ (n * r)) ≤ b * (d : ℝ) ^ ((n * b : ℝ) / 2) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hterm : ∀ r ∈ b.properDivisors, (d : ℝ) ^ (n * r) ≤ (d : ℝ) ^ ((n * b : ℝ) / 2) := by
    intro r hr
    rw [Nat.mem_properDivisors] at hr
    obtain ⟨⟨k, hk⟩, hlt⟩ := hr
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with h | h
      · interval_cases k <;> simp_all
      · exact h
    have hle : 2 * r ≤ b := by rw [hk]; exact Nat.mul_le_mul_left r hk2 |>.trans_eq' (by ring)
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hd1
    have : (2 : ℝ) * r ≤ b := by exact_mod_cast hle
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    nlinarith
  have hcard : (b.properDivisors.card : ℝ) ≤ b := by
    have hsub : b.properDivisors ⊆ Finset.range b := by
      intro x hx
      exact Finset.mem_range.mpr (Nat.mem_properDivisors.mp hx).2
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range b)
  calc (∑ r ∈ b.properDivisors, (d : ℝ) ^ (n * r))
      ≤ b.properDivisors.card • (d : ℝ) ^ ((n * b : ℝ) / 2) := Finset.sum_le_card_nsmul _ _ _ hterm
    _ = b.properDivisors.card * (d : ℝ) ^ ((n * b : ℝ) / 2) := by rw [nsmul_eq_mul]
    _ ≤ b * (d : ℝ) ^ ((n * b : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (by positivity) _)

theorem succ_le_two_pow (b : ℕ) : b + 1 ≤ 2 ^ b := by
  induction b with
  | zero => simp
  | succ b ih => rw [pow_succ]; omega

theorem sec5_3_count_exceeds_proof {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) (Δ : ℝ) :
    ∀ᶠ b : ℕ in Filter.atTop,
      (d : ℝ) ^ (n * b) - b * (d : ℝ) ^ ((n * b : ℝ) / 2) > Δ * (d : ℝ) ^ b := by
  rw [Filter.eventually_atTop]
  refine ⟨⌈|Δ|⌉₊ + 1, fun b hb => ?_⟩
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hXX : (d : ℝ) ^ (n * b) =
      (d : ℝ) ^ ((n * b : ℝ) / 2) * (d : ℝ) ^ ((n * b : ℝ) / 2) := by
    rw [← Real.rpow_add hdpos, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have hdbX : (d : ℝ) ^ b ≤ (d : ℝ) ^ ((n * b : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hd1
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    nlinarith
  have hb1 : 1 ≤ b := by omega
  have h2b : (2 : ℝ) * b ≤ (d : ℝ) ^ b := by
    have h1 : 2 * b ≤ 2 ^ b := by
      obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
      have := succ_le_two_pow c
      rw [pow_succ]
      omega
    have h2 : 2 ^ b ≤ d ^ b := Nat.pow_le_pow_left hd b
    exact_mod_cast h1.trans h2
  have hΔb : |Δ| < b := by
    have h1 := Nat.le_ceil |Δ|
    have h2 : ((⌈|Δ|⌉₊ + 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast hb
    push_cast at h2
    linarith
  have hXpos : 0 < (d : ℝ) ^ ((n * b : ℝ) / 2) := Real.rpow_pos_of_pos hdpos _
  have hΔ : Δ * (d : ℝ) ^ b ≤ |Δ| * (d : ℝ) ^ ((n * b : ℝ) / 2) := by
    have hpow : 0 ≤ (d : ℝ) ^ b := by positivity
    calc Δ * (d : ℝ) ^ b ≤ |Δ| * (d : ℝ) ^ b := mul_le_mul_of_nonneg_right (le_abs_self Δ) hpow
      _ ≤ |Δ| * (d : ℝ) ^ ((n * b : ℝ) / 2) := mul_le_mul_of_nonneg_left hdbX (abs_nonneg Δ)
  rw [hXX, gt_iff_lt]
  set X := (d : ℝ) ^ ((n * b : ℝ) / 2) with hX
  have hbig : (b : ℝ) + |Δ| < X := by linarith
  nlinarith

theorem lemma_2_1_consequences_proof {k : Type*} [Field k] {m : ℕ} {lam : Fin m → k}
    (h : MultIndep lam) :
    (∀ ν : Fin m → ℤ, ν ≠ 0 → ∀ e : ℕ, 0 < e → (∏ i, lam i ^ ν i) ^ e ≠ 1) ∧
      ∀ e : ℕ, 0 < e → ∀ i j, i ≠ j → lam i ^ e ≠ lam j ^ e := by
  obtain ⟨hne, hind⟩ := h
  constructor
  · intro ν hν e he hprod
    apply hν
    have hprod' : ∏ i, lam i ^ ((fun i => ν i * (e : ℤ)) i) = 1 := by
      rw [← hprod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [zpow_mul, zpow_natCast]
    have h0 := hind _ hprod'
    funext i
    have hi := congrFun h0 i
    simp only [Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero] at hi
    rcases hi with h1 | h1
    · exact h1
    · omega
  · intro e he i j hij heq
    let ν : Fin m → ℤ := Pi.single i (e : ℤ) - Pi.single j (e : ℤ)
    have hsingle : ∀ t : Fin m, ∏ l, lam l ^ (Pi.single t (e : ℤ) : Fin m → ℤ) l = lam t ^ e := by
      intro t
      rw [Fintype.prod_eq_single t (fun l hl => by simp [hl])]
      simp
    have hprod : ∏ l, lam l ^ ν l = 1 := by
      have hsplit : ∀ l, lam l ^ ν l =
          lam l ^ (Pi.single i (e : ℤ) : Fin m → ℤ) l * (lam l ^ (Pi.single j (e : ℤ) : Fin m → ℤ) l)⁻¹ := by
        intro l
        simp only [ν, Pi.sub_apply]
        rw [zpow_sub₀ (hne l), div_eq_mul_inv]
      simp_rw [hsplit]
      rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, hsingle i, hsingle j, heq,
        mul_inv_cancel₀ (pow_ne_zero _ (hne j))]
    have h0 := congrFun (hind ν hprod) i
    simp [ν, hij] at h0
    omega

end DMLPoly
