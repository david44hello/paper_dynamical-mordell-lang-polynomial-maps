-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DMLPoly.Defs
public import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

/-!
# The first surviving normal coefficient

For each fixed coefficient of the uniformizer the tangential calculation is a finite
exponential sum. We use Lech's theorem only for that sum. A single nonzero coefficient
suffices to bound the order of the first surviving normal layer.
-/

public section

namespace DMLPoly

open Finset

variable {k : Type*} [Field k]

open Polynomial in
private theorem recurrence_sum {n : ℕ} (b r : Fin n → k) :
    ∃ E : LinearRecurrence k, E.IsSolution (fun j ↦ ∑ i, b i * r i ^ j) := by
  let p : k[X] := ∏ i, (X - C (r i))
  have hp : p.Monic := monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _
  let E : LinearRecurrence k := ⟨p.natDegree, fun i ↦ -p.coeff i.val⟩
  have hroot (i : Fin n) : r i ^ p.natDegree =
      ∑ t : Fin p.natDegree, -p.coeff t.val * r i ^ t.val := by
    have hz : p.eval (r i) = 0 := by
      unfold p
      rw [eval_prod]
      exact prod_eq_zero (mem_univ i) (by simp)
    rw [eval_eq_sum_range, sum_range_succ, hp.coeff_natDegree, one_mul] at hz
    rw [← Fin.sum_univ_eq_sum_range (fun t ↦ p.coeff t * r i ^ t)] at hz
    simp only [neg_mul, sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_right hz
  refine ⟨E, fun j ↦ ?_⟩
  change ∑ i, b i * r i ^ (j + p.natDegree) =
    ∑ t : Fin p.natDegree, -p.coeff t.val * ∑ i, b i * r i ^ (j + t.val)
  simp_rw [pow_add, hroot, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

private theorem exp_sum_finite_fin (hSML : SkolemMahlerLech k) {n : ℕ} (b r : Fin n → k)
    (hb : ∃ i, b i ≠ 0) (hr : ∀ i, r i ≠ 0)
    (hsep : ∀ d : ℕ, 0 < d → Function.Injective (fun i ↦ r i ^ d)) :
    {j : ℕ | ∑ i, b i * r i ^ j = 0}.Finite := by
  obtain ⟨E, hE⟩ := recurrence_sum b r
  obtain ⟨F, P, hP, hZ⟩ := hSML E _ hE
  refine F.finite_toSet.subset ?_
  intro j hj
  rw [hZ] at hj
  rcases hj with hj | hj
  · exact hj
  obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hj
  obtain ⟨hp, _⟩ := Set.mem_iUnion.mp hp
  have hprog (t : ℕ) : ∑ i, b i * r i ^ (p.1 + p.2 * t) = 0 := by
    change p.1 + p.2 * t ∈ {j : ℕ | ∑ i, b i * r i ^ j = 0}
    rw [hZ]
    exact Or.inr (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp, t, rfl⟩⟩)
  have hv : (fun i ↦ b i * r i ^ p.1) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (hsep p.2 (hP p hp))
    intro i
    simpa only [pow_add, pow_mul, mul_assoc] using hprog i.val
  obtain ⟨i, hi⟩ := hb
  exact (mul_ne_zero hi (pow_ne_zero p.1 (hr i)) (congrFun hv i)).elim

private theorem exp_sum_finite (hSML : SkolemMahlerLech k) {ι : Type*} (s : Finset ι)
    (b r : ι → k) (hb : ∃ i ∈ s, b i ≠ 0) (hr : ∀ i, r i ≠ 0)
    (hsep : ∀ d : ℕ, 0 < d → Set.InjOn (fun i ↦ r i ^ d) (s : Set ι)) :
    {j : ℕ | ∑ i ∈ s, b i * r i ^ j = 0}.Finite := by
  let e := (Fintype.equivFin s).symm
  have he (j : ℕ) : ∑ i ∈ s, b i * r i ^ j =
      ∑ t, b (e t) * r (e t) ^ j :=
    ((e.sum_comp fun i ↦ b i * r i ^ j).trans (sum_coe_sort s (fun i ↦ b i * r i ^ j))).symm
  simp_rw [he]
  apply exp_sum_finite_fin hSML (fun t ↦ b (e t)) (fun t ↦ r (e t))
  · obtain ⟨i, hi, hbi⟩ := hb
    obtain ⟨t, ht⟩ := e.surjective ⟨i, hi⟩
    exact ⟨t, by simpa only [ht] using hbi⟩
  · exact fun _ ↦ hr _
  · exact fun d hd _ _ h ↦ e.injective (Subtype.ext (hsep d hd (e _).property (e _).property h))


open PowerSeries

variable {m : ℕ}

private abbrev Index (m : ℕ) := Option (Fin m) →₀ ℕ

private noncomputable def rate (lam : Fin m → k) (e : Index m) : k :=
  ∏ i, lam i ^ e (some i)

private theorem rate_ne {lam : Fin m → k} (hlam : MultIndep lam) (e : Index m) :
    rate lam e ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hlam.1 i)

private theorem rate_inj {lam : Fin m → k} (hlam : MultIndep lam)
    {e f : Index m} (hef : e none = f none) (d : ℕ) (hd : 0 < d)
    (h : rate lam e ^ d = rate lam f ^ d) : e = f := by
  let ν (i : Fin m) : ℤ := ((e (some i) : ℤ) - (f (some i) : ℤ)) * d
  have hz : ν = 0 := by
    apply hlam.2
    simp only [ν, zpow_mul, zpow_natCast, prod_pow]
    simp_rw [fun i ↦ zpow_sub₀ (hlam.1 i)]
    rw [prod_div_distrib, div_pow]
    simp only [zpow_natCast]
    exact div_eq_one_iff_eq (pow_ne_zero d (rate_ne hlam f)) |>.mpr h
  ext i
  cases i with
  | none => exact hef
  | some i =>
    have hzero : ((e (some i) : ℤ) - (f (some i) : ℤ)) * d = 0 := congrFun hz i
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right (by omega))

private theorem mem_box {σ : Type*} [Fintype σ] [DecidableEq σ] {e : σ →₀ ℕ} {N : ℕ} :
    e ∈ boundedExps σ N ↔ ∀ i, e i ≤ N := by
  rw [boundedExps, mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩ i
    exact Nat.lt_succ_iff.mp (mem_range.mp (Fintype.mem_piFinset.mp hv i))
  · intro h
    refine ⟨Finsupp.equivFunOnFinite e, Fintype.mem_piFinset.mpr ?_, ?_⟩
    · exact fun i ↦ mem_range.mpr (Nat.lt_succ_of_le (h i))
    · exact Finsupp.equivFunOnFinite.symm_apply_apply e

private theorem out_of_box {σ : Type*} [Fintype σ] [DecidableEq σ]
    (x : σ → PowerSeries k) (hx : ∀ i, constantCoeff (x i) = 0) (c : PowerSeries k)
    {e : σ →₀ ℕ} {N : ℕ} (he : e ∉ boundedExps σ N) :
    coeff N (c * ∏ i, x i ^ e i) = 0 := by
  rw [mem_box] at he
  push Not at he
  obtain ⟨i, hi⟩ := he
  refine (X_pow_dvd_iff (n := e i)).mp ?_ _ hi
  exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd (X_dvd_iff.mpr (hx i)) _).trans
    (dvd_prod_of_mem (fun t ↦ x t ^ e t) (mem_univ i))) _

variable (lam : Fin m → k) (w0 : Fin m → PowerSeries k) (u : ℕ → PowerSeries k)
    (Q : MvPowerSeries (Option (Fin m)) (PowerSeries k))

private noncomputable def amp (e : Index m) : PowerSeries k :=
  MvPowerSeries.coeff e Q * ∏ i, w0 i ^ e (some i)

private noncomputable def term (j : ℕ) (e : Index m) : PowerSeries k :=
  u j ^ e none * (amp w0 Q e * C (rate lam e ^ j))

private theorem split_term (j : ℕ) (e : Index m) :
    MvPowerSeries.coeff e Q * ∏ i, linPoint lam w0 u j i ^ e i =
      term lam w0 u Q j e := by
  rw [Fintype.prod_option]
  simp only [linPoint, Option.elim_none, Option.elim_some, mul_pow, ← map_pow,
    prod_mul_distrib, ← map_prod, term, amp, rate]
  simp_rw [← pow_mul, mul_comm j, pow_mul, prod_pow]
  ring


/-- A tangential exponent larger than `s` forces the whole amplitude into (π^(s+1)). -/
private theorem amp_box (hw : ∀ i, constantCoeff (w0 i) = 0) (e : Index m) (s : ℕ)
    (he : e ∉ boundedExps _ (e none + s)) :
    (s : ℕ∞) < (amp w0 Q e).order := by
  rw [mem_box] at he
  push Not at he
  obtain ⟨_ | i, hi⟩ := he
  · omega
  have hd : (X : PowerSeries k) ^ e (some i) ∣ amp w0 Q e :=
    dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd (X_dvd_iff.mpr (hw i)) _).trans
      (dvd_prod_of_mem (fun t ↦ w0 t ^ e (some t)) (mem_univ i))) _
  exact lt_of_lt_of_le (Nat.cast_lt.mpr (show s < e (some i) by omega))
    (nat_le_order _ _ (X_pow_dvd_iff.mp hd))

private noncomputable def layer (m a s : ℕ) : Finset (Index m) :=
  (boundedExps (Option (Fin m)) (a+s)).filter fun e ↦ e none = a

private theorem higher_term (hw : ∀ i, constantCoeff (w0 i) = 0)
    {a s j n : ℕ} (hmin : ∀ e : Index m, amp w0 Q e ≠ 0 → a ≤ e none)
    (hu : (u j).order = n) (hn : s < n) (e : Index m) (he : e ∉ layer m a s) :
    ((a*n+s : ℕ) : ℕ∞) < (term lam w0 u Q j e).order := by
  by_cases h : amp w0 Q e = 0
  · rw [term, h, zero_mul, mul_zero, order_zero]
    exact ENat.natCast_lt_top _
  rw [term, order_mul, order_pow, hu, nsmul_eq_mul, ← Nat.cast_mul]
  rcases (hmin e h).eq_or_lt with h' | h'
  · subst a
    rw [order_mul]
    rw [layer, mem_filter, and_iff_left rfl] at he
    have hgt := amp_box w0 Q hw e s he
    rw [Nat.cast_add]
    exact (ENat.add_lt_add_iff_left (ENat.natCast_ne_top _)).mpr (hgt.trans_le le_self_add)
  · have hlt : a*n+s < e none*n := by
      calc
        _ < a*n+n := Nat.add_lt_add_left hn _
        _ = (a+1)*n := by ring
        _ ≤ _ := Nat.mul_le_mul_right n h'
    exact (Nat.cast_lt.mpr hlt).trans_le le_self_add


private theorem coeff_layer (hw : ∀ i, constantCoeff (w0 i) = 0)
    {a s j n : ℕ} (hmin : ∀ e : Index m, amp w0 Q e ≠ 0 → a ≤ e none)
    (hu : (u j).order = n) (hu' : constantCoeff (u j) = 0) (hn : s < n)
    {t : ℕ} (ht : t ≤ a*n+s) :
    coeff t (psEval Q (linPoint lam w0 u j)) =
    coeff t (u j ^ a * ∑ e ∈ layer m a s, amp w0 Q e * C (rate lam e ^ j)) := by
  have hzero (o) : constantCoeff (linPoint lam w0 u j o) = 0 := by
    cases o <;> simp [linPoint, hu', hw]
  rw [psEval, coeff_mk, mul_sum, map_sum]
  simp_rw [split_term]
  let U := boundedExps (Option (Fin m)) t ∪ layer m a s
  trans ∑ e ∈ U, coeff t (term lam w0 u Q j e)
  · refine sum_subset subset_union_left ?_
    intro e _ he
    rw [← split_term]
    exact out_of_box _ hzero _ he
  · symm
    calc
      _ = ∑ e ∈ layer m a s, coeff t (term lam w0 u Q j e) := by
        exact sum_congr rfl fun e he ↦ by rw [term, (mem_filter.mp he).2]
      _ = _ := sum_subset subset_union_right fun e _ he ↦
        coeff_of_lt_order t ((Nat.cast_le.mpr ht).trans_lt
          (higher_term lam w0 u Q hw hmin hu hn e he))

private theorem layer_detects (hw : ∀ i, constantCoeff (w0 i) = 0)
    {a s j n : ℕ} (hmin : ∀ e : Index m, amp w0 Q e ≠ 0 → a ≤ e none)
    (hu : (u j).order = n) (hu' : constantCoeff (u j) = 0) (hn : s < n)
    (hz : psEval Q (linPoint lam w0 u j) = 0) :
    ∑ e ∈ layer m a s, coeff s (amp w0 Q e) * rate lam e ^ j = 0 := by
  let H := ∑ e ∈ layer m a s, amp w0 Q e * C (rate lam e ^ j)
  have hbound : ((a*n+s+1 : ℕ) : ℕ∞) ≤ (u j ^ a * H).order := by
    apply nat_le_order
    intro t ht
    unfold H
    rw [← coeff_layer lam w0 u Q hw hmin hu hu' hn (Nat.le_of_lt_succ ht), hz, map_zero]
  have hs : coeff s H = 0 := by
    by_contra h
    have hle : (u j ^ a * H).order ≤ ((a*n+s : ℕ) : ℕ∞) := by
      rw [order_mul, order_pow, nsmul_eq_mul, hu, Nat.cast_add, Nat.cast_mul]
      exact add_le_add le_rfl (order_le s h)
    exact (Nat.not_succ_le_self _) (Nat.cast_le.mp (hbound.trans hle))
  simpa only [H, map_sum, coeff_mul_C] using hs


/-- Lemma 4.2. A surviving tangential monomial in the first nonzero normal
layer witnesses a coefficient whose exponential sum is not identically zero. -/
theorem lemma_4_2_proof {k : Type*} [Field k] [CharZero k] (hSML : SkolemMahlerLech k) {m : ℕ}
    (lam : Fin m → k) (hlam : MultIndep lam) (w0 : Fin m → PowerSeries k)
    (hw0 : ∀ i, PowerSeries.constantCoeff (w0 i) = 0) (u : ℕ → PowerSeries k)
    (hu0 : ∀ j, u j ≠ 0) (hu : ∀ j, PowerSeries.constantCoeff (u j) = 0) {D : ℕ} (hD : 2 ≤ D)
    (hgrowth : ∀ j, ((D ^ j : ℕ) : ℕ∞) * (u 0).order ≤ (u j).order)
    (Q : MvPowerSeries (Option (Fin m)) (PowerSeries k)) :
    (∀ j, psEval Q (linPoint lam w0 u j) = 0) ∨
      {j : ℕ | psEval Q (linPoint lam w0 u j) = 0}.Finite := by
  classical
  by_cases hex : ∃ a : ℕ, ∃ e : Index m, e none = a ∧ amp w0 Q e ≠ 0
  · right
    let a := Nat.find hex
    obtain ⟨e, he, hnz⟩ := Nat.find_spec hex
    have hmin : ∀ f : Index m, amp w0 Q f ≠ 0 → a ≤ f none :=
      fun f hf ↦ Nat.find_min' hex ⟨f, rfl, hf⟩
    let s := (amp w0 Q e).order.toNat
    have hcoeff : coeff s (amp w0 Q e) ≠ 0 := coeff_order hnz
    have hmem : e ∈ layer m a s := by
      refine mem_filter.mpr ⟨?_, he⟩
      rw [← show e none = a from he]
      exact by_contra fun h ↦ (amp_box w0 Q hw0 e s h).not_ge (order_le s hcoeff)
    have hfinite := exp_sum_finite hSML (layer m a s)
      (fun f ↦ coeff s (amp w0 Q f)) (rate lam) ⟨e, hmem, hcoeff⟩ (rate_ne hlam)
      (fun d hd _ hf _ hg ↦ rate_inj hlam
        ((mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm) d hd)
    refine ((range s).finite_toSet.union hfinite).subset ?_
    intro j hj
    by_cases hjs : j < s
    · exact Or.inl (mem_range.mpr hjs)
    have huord := coe_toNat_order (hu0 j)
    have hlow : (1 : ℕ∞) ≤ (u 0).order :=
      one_le_order_iff_constCoeff_eq_zero.mpr (hu 0)
    have hgt : s < (u j).order.toNat := by
      apply ENat.natCast_lt_natCast.mp
      rw [huord]
      calc
        _ < ((D ^ j : ℕ) : ℕ∞) := Nat.cast_lt.mpr ((le_of_not_gt hjs).trans_lt
          (Nat.lt_pow_self hD))
        _ ≤ ((D ^ j : ℕ) : ℕ∞) * (u 0).order := le_mul_of_one_le_right' hlow
        _ ≤ _ := hgrowth j
    exact Or.inr (layer_detects lam w0 u Q hw0 hmin huord.symm (hu j) hgt hj)
  · left
    intro j
    ext t
    rw [psEval, coeff_mk, map_zero]
    refine sum_eq_zero fun e _ ↦ ?_
    have hzero : amp w0 Q e = 0 := by_contra fun h ↦ hex ⟨_, e, rfl, h⟩
    rw [split_term, term, hzero, zero_mul, mul_zero, map_zero]

end DMLPoly
