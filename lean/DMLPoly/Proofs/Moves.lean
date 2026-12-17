-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DMLPoly.Defs
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Logic.Relation
import DMLPoly.Proofs.Arith
import DMLPoly.Proofs.RootChoice
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Connecting exact-period tuples by coordinate and ratio moves

Every move preserves the tuple's exact period. Conversely, choose one distinguished
coordinate, increase its period by successive least common multiples and then use
it as a denominator to set all other coordinates to one.
-/

public section

namespace DMLPoly

open Function

variable {n d b : ℕ}

private noncomputable abbrev per (d : ℕ) {M : Type*} [Monoid M] (z : M) :=
  minimalPeriod (powMap d) z

private def step (d : ℕ) (x y : Fin n → ℂ) : Prop :=
  ∃ i : Fin n, (∀ k, k ≠ i → x k = y k) ∧
    (per d (x i) = per d (y i) ∨
      ∃ j, j ≠ i ∧ x j ≠ 0 ∧ per d (x i / x j) = per d (y i / y j))

private abbrev path (d : ℕ) (x y : Fin n → ℂ) := Relation.EqvGen (step d) x y

variable {x y z : Fin n → ℂ} {i j : Fin n}

private theorem chain (h : path d x y) (h' : path d y z) : path d x z :=
  .trans _ _ _ h h'

private theorem tuple_period (x : Fin n → ℂ) (d r : ℕ) :
    per d x ∣ r ↔ ∀ i, per d (x i) ∣ r := by
  simp only [per, ← isPeriodicPt_iff_minimalPeriod_dvd]
  change IsPeriodicPt (Pi.map fun _ : Fin n ↦ powMap (K := ℂ) d) r x ↔ _
  exact isPeriodicPt_piMap

private theorem coordinate_dvd (x : Fin n → ℂ) (d : ℕ) (i : Fin n) :
    per d (x i) ∣ per d x := (tuple_period x d _).mp dvd_rfl i

private theorem ratio_dvd (d r : ℕ) (x y : ℂ) (hy : y ≠ 0) (hr : per d y ∣ r) :
    per d (x / y) ∣ r ↔ per d x ∣ r := by
  simp only [per, ← isPeriodicPt_iff_minimalPeriod_dvd, IsPeriodicPt, IsFixedPt,
    powMap_iterate, div_pow] at hr ⊢
  rw [hr, div_left_inj' hy]

private theorem step_period (h : step d x y) : per d x = per d y := by
  obtain ⟨i, hi, he⟩ := h
  apply Nat.dvd_antisymm
  · rw [tuple_period]
    intro k
    by_cases hk : k = i
    · subst k
      rcases he with he | ⟨j,hj,h0,he⟩
      · rw [he]; exact coordinate_dvd _ _ _
      rw [hi j hj] at he h0
      have hdiv := coordinate_dvd y d j
      rw [← ratio_dvd _ _ _ _ h0 hdiv, he, ratio_dvd _ _ _ _ h0 hdiv]
      exact coordinate_dvd _ _ _
    rw [hi k hk]; exact coordinate_dvd _ _ _
  · rw [tuple_period]
    intro k
    by_cases hk : k = i
    · subst k
      rcases he with he | ⟨j,hj,h0,he⟩
      · rw [← he]; exact coordinate_dvd _ _ _
      rw [← hi j hj] at he
      have hdiv := coordinate_dvd x d j
      rw [← ratio_dvd _ _ _ _ h0 hdiv, ← he, ratio_dvd _ _ _ _ h0 hdiv]
      exact coordinate_dvd _ _ _
    rw [← hi k hk]; exact coordinate_dvd _ _ _

private theorem path_period (h : path d x y) : per d x = per d y := by
  induction h with
  | rel _ _ h => exact step_period h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

private theorem coord (x : Fin n → ℂ) (i : Fin n) (z : ℂ)
    (h : per d (x i) = per d z) : path d x (update x i z) := by
  exact .rel _ _ ⟨i, fun k hk ↦ (update_of_ne hk _ _).symm, Or.inl (by rwa [update_self])⟩

private theorem ratio (x : Fin n → ℂ) (i j : Fin n) (z : ℂ) (hj : j ≠ i)
    (h0 : x j ≠ 0) (h : per d (x i / x j) = per d (z / x j)) :
    path d x (update x i z) :=
  .rel _ _ ⟨i, fun k hk ↦ (update_of_ne hk _ _).symm,
    Or.inr ⟨j,hj,h0,by rwa [update_self, update_of_ne hj]⟩⟩

private theorem period_root {a : ℕ} {z : ℂ} (hd : 2 ≤ d) (ha : 0 < a)
    (hz : orderOf z = d ^ a - 1) : per d z = a :=
  lemma_2_1_primitive_root_period_proof hd ha (IsPrimitiveRoot.iff_orderOf.mpr hz)

private theorem root_with_period {a : ℕ} (hd : 2 ≤ d) (ha : 0 < a) :
    ∃ z : ℂ, z ≠ 0 ∧ orderOf z = d ^ a - 1 ∧ per d z = a := by
  have hp : d ^ a - 1 ≠ 0 := (Nat.sub_pos_of_lt (one_lt_pow' hd ha.ne')).ne'
  have h := Complex.isPrimitiveRoot_exp _ hp
  exact ⟨_, h.ne_zero hp, h.eq_orderOf.symm, period_root hd ha h.eq_orderOf.symm⟩


/-- Increasing the period of one coordinate leaves every other period unchanged. -/
private theorem merge (hd : 2 ≤ d) (hx : 0 < per d x) (hji : j ≠ i) :
    ∃ y, path d x y ∧ per d (y i) = Nat.lcm (per d (x i)) (per d (x j)) ∧
      ∀ k, k ≠ i → per d (y k) = per d (x k) := by
  let a := per d (x i)
  let c := per d (x j)
  let s := Nat.lcm a c
  have ha : 0 < a := Nat.pos_of_dvd_of_pos (coordinate_dvd x d i) hx
  have hc : 0 < c := Nat.pos_of_dvd_of_pos (coordinate_dvd x d j) hx
  have hs : 0 < s := Nat.lcm_pos ha hc
  obtain ⟨v, hv, hvord, hvc⟩ := root_with_period hd hc
  obtain ⟨w, hw, hwv⟩ := sec5_2_ratio_period_proof hd ha hc hvord
  obtain ⟨z, hz, hzv⟩ := sec5_2_ratio_period_proof hd hs hc hvord
  rw [Nat.lcm_eq_left (show c ∣ s from Nat.dvd_lcm_right a c)] at hzv
  let t := update x j v
  let r := update t i w
  have h₁ : path d x t := coord _ _ _ hvc.symm
  have h₂ : path d t r := coord _ _ _ (by
    rw [show t i = x i from update_of_ne hji.symm _ _, period_root hd ha hw])
  have hrj : r j = v := by simp [r, t, hji]
  have h₃ : path d r (update r i z) := ratio _ i j z hji (by rwa [hrj]) (by
    rw [hrj, show r i = w from update_self ..]; exact hwv.trans hzv.symm)
  refine ⟨_, chain h₁ (chain h₂ h₃), ?_, ?_⟩
  · rw [update_self]; exact period_root hd hs hz
  · intro k hk
    simp only [r, t, update_of_ne hk]
    by_cases h : k = j
    · subst k
      rw [update_self]; exact hvc
    rw [update_of_ne h]

private theorem accumulate (hd : 2 ≤ d) (hx : 0 < per d x) (i : Fin n) (S : Finset (Fin n)) :
    ∃ y, path d x y ∧ (∀ k ∈ S, per d (y k) ∣ per d (y i)) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨x, .refl _, by simp⟩
  | @insert j S _ ih =>
    obtain ⟨y, hy, hyS⟩ := ih
    by_cases hji : j = i
    · subst j
      exact ⟨y, hy, by simpa using hyS⟩
    have hypos : 0 < per d y := by rwa [← path_period hy]
    obtain ⟨z, hz, hzi, hrest⟩ := merge hd hypos hji
    refine ⟨z, chain hy hz, fun k hk ↦ ?_⟩
    by_cases hki : k = i
    · rw [hki]
    rw [hrest k hki, hzi]
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact Nat.dvd_lcm_right _ _
    · exact (hyS k hk).trans (Nat.dvd_lcm_left _ _)

private theorem full_period (hd : 2 ≤ d) (hx : 0 < per d x) (i : Fin n) :
    ∃ y, path d x y ∧ per d (y i) = per d x := by
  obtain ⟨y, hy, h⟩ := accumulate hd hx i Finset.univ
  refine ⟨y, hy, ?_⟩
  rw [path_period hy]
  exact Nat.dvd_antisymm (coordinate_dvd _ _ _)
    ((tuple_period y _ _).mpr fun k ↦ h k (Finset.mem_univ _))


private theorem set_one (hd : 2 ≤ d) (hb : 0 < b) (hx : per d x = b)
    (hij : i ≠ j) (hi : x i ≠ 0) (ho : orderOf (x i) = d ^ b - 1) :
    path d x (update x j 1) := by
  have hj := coordinate_dvd x d j
  rw [hx] at hj
  have hpos := Nat.pos_of_dvd_of_pos hj hb
  obtain ⟨w, hw, hratio⟩ := sec5_2_ratio_period_proof hd hpos hb ho
  rw [Nat.lcm_eq_right hj] at hratio
  have h₁ := coord x j w (period_root hd hpos hw).symm
  have h_inv : per d (1 / x i) = b := by
    have hper : per d (1 / x i) = per d (x i) := by
      apply minimalPeriod_eq_minimalPeriod_iff.mpr
      intro r
      simp only [IsPeriodicPt, IsFixedPt, powMap_iterate, one_div, inv_pow, inv_inj]
    exact hper.trans (period_root hd hb ho)
  have h₂ := ratio (d := d) (update x j w) j i 1 hij
    (by rwa [update_of_ne hij]) (by
      rw [update_of_ne hij, update_self]
      exact hratio.trans h_inv.symm)
  simpa only [update_idem] using chain h₁ h₂

private theorem clear_others (hd : 2 ≤ d) (hb : 0 < b) (hx : per d x = b)
    (hi : x i ≠ 0) (ho : orderOf (x i) = d ^ b - 1) (S : Finset (Fin n)) :
    ∃ y, path d x y ∧ y i = x i ∧ ∀ k ∈ S, k ≠ i → y k = 1 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨x, .refl _, rfl, by simp⟩
  | @insert j S _ ih =>
    obtain ⟨y, hy, hyi, hS⟩ := ih
    by_cases hij : i = j
    · subst j
      exact ⟨y, hy, hyi, by simpa using hS⟩
    have ht := set_one hd hb ((path_period hy).symm.trans hx) hij
      (by rwa [hyi]) (by rwa [hyi])
    refine ⟨_, chain hy ht, (update_of_ne hij _ _).trans hyi, ?_⟩
    intro k hk hki
    by_cases hkj : k = j
    · rw [hkj, update_self]
    rw [update_of_ne hkj]
    exact hS k ((Finset.mem_insert.mp hk).resolve_left hkj) hki

private theorem normal_form (hd : 2 ≤ d) (hb : 0 < b) (hx : per d x = b) (i : Fin n)
    {v : ℂ} (hv : v ≠ 0) (ho : orderOf v = d ^ b - 1) :
    path d x (update (fun _ ↦ 1) i v) := by
  obtain ⟨y, hy, hyi⟩ := full_period hd (show 0 < per d x by rwa [hx]) i
  have hz := chain hy (coord y i v ((hyi.trans hx).trans (period_root hd hb ho).symm))
  obtain ⟨w, hw, hwi, hrest⟩ := clear_others hd hb ((path_period hz).symm.trans hx)
    (i := i) (by rwa [update_self]) (by rwa [update_self]) Finset.univ
  have he : w = update (fun _ ↦ 1) i v := by
    funext k
    by_cases h : k = i
    · subst k
      simpa using hwi
    rw [update_of_ne h]; exact hrest k (Finset.mem_univ _) h
  rw [← he]
  exact chain hz hw

/-- The equivalence relation generated by the two moves of §5.1 has the exact-period
fibres of coordinatewise powering as its classes on periodic tuples. -/
theorem sec5_2_tuple_connectivity_proof {n d b : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (hb : 1 ≤ b)
    (x y : Fin n → ℂ) (hx : Function.minimalPeriod (powMap d) x = b) :
    Relation.EqvGen (fun v w : Fin n → ℂ ↦
      ∃ i : Fin n, (∀ k, k ≠ i → v k = w k) ∧
        (Function.minimalPeriod (powMap d) (v i) = Function.minimalPeriod (powMap d) (w i) ∨
         ∃ j, j ≠ i ∧ v j ≠ 0 ∧ Function.minimalPeriod (powMap d) (v i / v j) =
           Function.minimalPeriod (powMap d) (w i / w j))) x y ↔
    Function.minimalPeriod (powMap d) y = b := by
  change path d x y ↔ per d y = b
  constructor
  · exact fun h ↦ (path_period h).symm.trans hx
  · intro hy
    obtain ⟨v, hv, ho, _⟩ := root_with_period hd hb
    let i : Fin n := ⟨0,hn⟩
    exact chain (normal_form hd hb hx i hv ho) (.symm _ _ (normal_form hd hb hy i hv ho))

end DMLPoly
