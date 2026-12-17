-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DMLPoly.Defs
public import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic.Ring

/-!
# Formal tangential linearization

The substitution operator for a diagonal linear part is triangular by total degree.
Its action on the first possible homogeneous component is diagonal, even if one
eigenvalue is zero. The same degree recursion constructs the inverse coordinates.
-/

public section

namespace DMLPoly.Formal

open MvPowerSeries

variable {σ R : Type*} [CommRing R]

private def weight (a : σ → R) (e : σ →₀ ℕ) : R :=
  e.prod fun i r ↦ a i ^ r

private def First (e : σ →₀ ℕ) (c : R) (f : MvPowerSeries σ R) : Prop :=
  (e.degree : ℕ∞) ≤ f.order ∧ homogeneousComponent e.degree f = monomial e c

private theorem first_mul {e d : σ →₀ ℕ} {a b : R} {f g : MvPowerSeries σ R}
    (hf : First e a f) (hg : First d b g) : First (e+d) (a*b) (f*g) := by
  constructor
  · rw [map_add, Nat.cast_add]
    exact (add_le_add hf.1 hg.1).trans le_order_mul
  · rw [map_add, homogeneousComponent_mul_of_le_order hf.1 hg.1, hf.2, hg.2,
      monomial_mul_monomial]

private theorem first_one : First (0 : σ →₀ ℕ) (1 : R) 1 := by
  classical
  constructor
  · simp
  · ext e
    rw [coeff_homogeneousComponent, coeff_monomial]
    by_cases h : e = 0 <;> simp [Finsupp.degree_eq_zero_iff, coeff_one, h]

private theorem first_monomial {S : σ → MvPowerSeries σ R} {a : σ → R}
    (h : ∀ i, First (Finsupp.single i 1) (a i) (S i)) (e : σ →₀ ℕ) :
    First e (weight a e) (e.prod fun i r ↦ S i ^ r) := by
  classical
  unfold weight
  induction e using Finsupp.induction_linear with
  | zero => simpa using (first_one (σ := σ) (R := R))
  | add d e hd he =>
    simp only [Finsupp.prod_add_index (fun _ _ ↦ pow_zero _) (fun _ _ ↦ pow_add _)]
    exact first_mul hd he
  | single i r =>
    rw [Finsupp.prod_single_index, Finsupp.prod_single_index] <;> try simp only [pow_zero]
    induction r with
    | zero => simpa using (first_one (σ := σ) (R := R))
    | succ r ih =>
      rw [Finsupp.single_add, pow_succ, pow_succ]
      exact first_mul ih (h i)

private theorem first_linear {S : σ → MvPowerSeries σ R} {a : σ → R}
    (h : ∀ i, 2 ≤ (S i - a i • X i).order) (i : σ) :
    First (Finsupp.single i 1) (a i) (S i) := by
  classical
  have hcoeff (e : σ →₀ ℕ) (he : e.degree < 2) :
      coeff e (S i) = coeff e (monomial (Finsupp.single i 1) (a i)) := by
    have hz := coeff_of_lt_order
      ((show (e.degree : ℕ∞) < 2 by exact_mod_cast he).trans_le (h i))
    rw [map_sub, sub_eq_zero, map_smul, smul_eq_mul, coeff_X] at hz
    rw [hz, coeff_monomial]
    split <;> simp
  constructor
  · rw [Finsupp.degree_single]
    apply nat_le_order
    intro e he
    rw [hcoeff e (by omega), coeff_monomial_ne _ _]
    rintro rfl
    simp at he
  · ext e
    rw [Finsupp.degree_single, coeff_homogeneousComponent]
    split
    · exact hcoeff e (by omega)
    · symm
      apply coeff_monomial_ne
      rintro rfl
      simp_all

private theorem vanish_constant {S : σ → MvPowerSeries σ R} {a : σ → R}
    (h : ∀ i, 2 ≤ (S i - a i • X i).order) (i : σ) : constantCoeff (S i) = 0 := by
  apply one_le_order_iff_constCoeff_eq_zero.mp
  simpa using (first_linear h i).1

variable [Finite σ]

private theorem coeff_diagonal {S : σ → MvPowerSeries σ R} {a : σ → R}
    (h : ∀ i, 2 ≤ (S i - a i • X i).order)
    (f : MvPowerSeries σ R) (e : σ →₀ ℕ)
    (hlo : ∀ j : σ →₀ ℕ, j.degree < e.degree → coeff j f = 0) :
    coeff e (subst S f) = coeff e f * weight a e := by
  rw [coeff_subst (hasSubst_of_constantCoeff_zero (vanish_constant h)), finsum_eq_single _ e]
  · rw [smul_eq_mul]
    have hh := congrArg (coeff e) (first_monomial (first_linear h) e).2
    rw [coeff_homogeneousComponent, ite_eq_left rfl, coeff_monomial_same] at hh
    rw [hh]
  · intro j hj
    obtain hlt|heq|hgt := lt_trichotomy j.degree e.degree
    · rw [hlo j hlt, zero_smul]
    · have hh := congrArg (coeff e) (first_monomial (first_linear h) j).2
      rw [coeff_homogeneousComponent, ite_eq_left heq.symm, coeff_monomial_ne hj.symm] at hh
      rw [hh, smul_zero]
    · rw [coeff_of_lt_order ((Nat.cast_lt.mpr hgt).trans_le
        (first_monomial (first_linear h) j).1), smul_zero]


omit [Finite σ] in
/-- Solve an additive equation by recursion on the degree, when its diagonal
entries on monomials of degree at least two are units. -/
private theorem triangular_solve (L : MvPowerSeries σ R →+ MvPowerSeries σ R)
    (diag : (σ →₀ ℕ) → R) (hd : ∀ e, 2 ≤ e.degree → IsUnit (diag e))
    (hl : ∀ (f : MvPowerSeries σ R) (e : σ →₀ ℕ),
      (∀ j : σ →₀ ℕ, j.degree < e.degree → coeff j f = 0) →
      coeff e (L f) = coeff e f * diag e)
    (v : MvPowerSeries σ R) (hv : 2 ≤ v.order) :
    ∃ f, 2 ≤ f.order ∧ L f = v := by
  classical
  let wf := (measure (fun e : σ →₀ ℕ ↦ e.degree)).wf
  let step (e : σ →₀ ℕ) (prev : ∀ j : σ →₀ ℕ, j.degree < e.degree → R) : R :=
    if h : 2 ≤ e.degree then
      let g : MvPowerSeries σ R := fun j ↦ if hj : j.degree < e.degree then prev j hj else 0
      (coeff e v - coeff e (L g)) * ↑((hd e h).unit⁻¹)
    else 0
  let f : MvPowerSeries σ R := wf.fix (C := fun _ ↦ R) step
  have heq (e : σ →₀ ℕ) : coeff e f = step e (fun j _ ↦ coeff j f) :=
    wf.fix_eq (C := fun _ ↦ R) step e
  have hsmall (e : σ →₀ ℕ) (he : e.degree < 2) : coeff e f = 0 := by
    rw [heq]
    simp only [step, dite_eq_right (not_le.mpr he)]
  refine ⟨f, by exact_mod_cast nat_le_order hsmall, ?_⟩
  apply MvPowerSeries.ext
  intro e
  by_cases he : 2 ≤ e.degree
  · let g : MvPowerSeries σ R := fun j ↦ if j.degree < e.degree then coeff j f else 0
    have hdiff : coeff e (L (f-g)) = coeff e (f-g) * diag e := by
      apply hl
      intro j hj
      rw [map_sub]
      exact sub_eq_zero.mpr (ite_eq_left hj).symm
    have hg : coeff e g = 0 := ite_eq_right (lt_irrefl _)
    have hstep : coeff e f = (coeff e v - coeff e (L g)) * ↑((hd e he).unit⁻¹) := by
      rw [heq e]
      unfold step
      rw [dite_eq_left he]
      rfl
    rw [map_sub, map_sub, map_sub, hg, sub_zero, hstep, mul_assoc, (hd e he).val_inv_mul,
      mul_one] at hdiff
    exact sub_left_injective hdiff
  · have he' := not_le.mp he
    rw [hl f e (fun j hj ↦ hsmall j (hj.trans he')), hsmall e he', zero_mul]
    exact (coeff_of_lt_order ((show (e.degree : ℕ∞) < 2 by exact_mod_cast he').trans_le hv)).symm


private theorem solve_substitution {S : σ → MvPowerSeries σ R} {a : σ → R}
    (h : ∀ i, 2 ≤ (S i - a i • X i).order) (μ : R)
    (hunit : ∀ e : σ →₀ ℕ, 2 ≤ e.degree → IsUnit (weight a e - μ))
    (v : MvPowerSeries σ R) (hv : 2 ≤ v.order) :
    ∃ f : MvPowerSeries σ R, 2 ≤ f.order ∧ subst S f - μ • f = v := by
  let H := hasSubst_of_constantCoeff_zero (vanish_constant h)
  let L : MvPowerSeries σ R →+ MvPowerSeries σ R :=
    { toFun := fun f ↦ subst S f - μ • f
      map_zero' := by rw [← substAlgHom_apply H, map_zero, smul_zero, sub_zero]
      map_add' := fun f g ↦ by rw [subst_add H, smul_add, add_sub_add_comm] }
  refine triangular_solve L (fun e ↦ weight a e - μ) hunit ?_ v hv
  intro f e hlo
  change coeff e (subst S f - μ • f) = _
  rw [map_sub, coeff_diagonal h f e hlo, map_smul, smul_eq_mul, mul_sub, mul_comm μ]

private theorem left_inverse {W : σ → MvPowerSeries σ R}
    (hW : ∀ i, 2 ≤ (W i - X i).order) :
    ∃ U : σ → MvPowerSeries σ R, (∀ i, 2 ≤ (U i - X i).order) ∧
      (∀ i, subst W (U i) = X i)  := by
  have h : ∀ i, 2 ≤ (W i - (1 : R) • X i).order := by simpa using hW
  have hsub := hasSubst_of_constantCoeff_zero (vanish_constant h)
  have left_inv (i : σ) : ∃ g : MvPowerSeries σ R,
      2 ≤ (g - X i).order ∧ subst W g = X i := by
    have htarget : 2 ≤ (X i - W i).order := by
      rw [← neg_sub, order_neg]; exact hW i
    obtain ⟨f, hf, he⟩ := solve_substitution h 0
      (by intro e _; simp [weight]) _ htarget
    rw [zero_smul, sub_zero] at he
    refine ⟨f + X i, by simpa using hf, ?_⟩
    rw [subst_add hsub, he, subst_X hsub, sub_add_cancel]
  choose U hu hleft using left_inv
  exact ⟨U, hu, hleft⟩

private theorem invert_coordinates {W : σ → MvPowerSeries σ R}
    (hW : ∀ i, 2 ≤ (W i - X i).order) :
    ∃ U : σ → MvPowerSeries σ R, (∀ i, 2 ≤ (U i - X i).order) ∧
      (∀ i, subst W (U i) = X i) ∧ (∀ i, subst U (W i) = X i) := by
  have h : ∀ i, 2 ≤ (W i - (1 : R) • X i).order := by simpa using hW
  have hsub := hasSubst_of_constantCoeff_zero (vanish_constant h)
  obtain ⟨U, hu, hleft⟩ := left_inverse hW
  have hu' : ∀ i, 2 ≤ (U i - (1 : R) • X i).order := by simpa using hu
  have husub := hasSubst_of_constantCoeff_zero (vanish_constant hu')
  obtain ⟨V, _, hv⟩ := left_inverse hu
  have heq : W = V := by
    funext i
    calc
      _ = subst W (X (R := R) i) := (subst_X hsub _).symm
      _ = subst W (subst U (V i)) := by rw [hv]
      _ = subst X (V i) := by
        rw [subst_comp_subst_apply husub hsub, funext hleft]
      _ = V i := by rw [← map_algebraMap_eq_subst_X]; simp
  exact ⟨U, hu, hleft, fun i ↦ by rw [heq, hv]⟩


variable {k : Type*} [Field k] {m : ℕ}

/-- The divisor for a tangential monomial is a nonzero constant. Monomials
containing the normal variable instead have divisor minus the eigenvalue. -/
private theorem divisor_unit {lam : Fin m → k} (hlam : MultIndep lam) (i : Fin m)
    (e : Option (Fin m) →₀ ℕ) (he : 2 ≤ e.degree) :
    IsUnit (weight (fun o ↦ o.elim (0 : PowerSeries k) fun j ↦ PowerSeries.C (lam j)) e -
      PowerSeries.C (lam i)) := by
  rw [weight, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_option]
  simp only [Option.elim_some, Option.elim_none, ← map_pow, ← map_prod]
  by_cases h : e none = 0
  · rw [h, pow_zero, one_mul, ← map_sub]
    apply IsUnit.map
    apply isUnit_iff_ne_zero.mpr
    apply sub_ne_zero.mpr
    intro heq
    let v := Finsupp.single i (1 : ℕ)
    have hv : ∏ j, lam j ^ v j = lam i := by
      rw [← Finsupp.prod_fintype v (fun j n ↦ lam j ^ n) (fun _ ↦ pow_zero _)]
      unfold v
      rw [Finsupp.prod_single_index, pow_one]
      exact pow_zero _
    have hz : (fun j ↦ (e (some j) : ℤ) - (v j : ℤ)) = 0 := by
      apply hlam.2
      simp_rw [fun j ↦ zpow_sub₀ (hlam.1 j)]
      rw [Finset.prod_div_distrib]
      simp only [zpow_natCast, hv, heq, div_self (hlam.1 i)]
    have he' : e = Finsupp.single (some i) 1 := by
      ext o
      cases o with
      | none => simpa using h
      | some j =>
        have hej : e (some j) = v j := by exact_mod_cast sub_eq_zero.mp (congrFun hz j)
        simp [hej, v, Finsupp.single_apply]
    rw [he', Finsupp.degree_single] at he
    omega
  · rw [zero_pow h, zero_mul, zero_sub]
    exact ((isUnit_iff_ne_zero.mpr (hlam.1 i)).map PowerSeries.C).neg

private theorem change_one {lam : Fin m → k} (hlam : MultIndep lam)
    {S : Option (Fin m) → MvPowerSeries (Option (Fin m)) (PowerSeries k)}
    (h : ∀ o, 2 ≤ (S o - (o.elim (0 : PowerSeries k) fun i ↦ PowerSeries.C (lam i)) • X o).order)
    (i : Fin m) : ∃ w : MvPowerSeries (Option (Fin m)) (PowerSeries k),
      2 ≤ (w - X (some i)).order ∧ subst S w = PowerSeries.C (lam i) • w := by
  let μ := PowerSeries.C (lam i)
  have ht : 2 ≤ (μ • X (some i) - S (some i)).order := by
    rw [← neg_sub, order_neg]; exact h (some i)
  obtain ⟨g,hg,he⟩ := solve_substitution h μ (divisor_unit hlam i) _ ht
  have hh := hasSubst_of_constantCoeff_zero (vanish_constant h)
  refine ⟨g + X (some i), by simpa using hg, ?_⟩
  rw [subst_add hh, subst_X hh, smul_add]
  rw [sub_eq_iff_eq_add.mp he]
  change μ • X (some i) - S (some i) + μ • g + S (some i) = μ • g + μ • X (some i)
  abel

end DMLPoly.Formal

namespace DMLPoly
open MvPowerSeries Formal

/-- Formal part of Lemma 4.1 after diagonalization and removal of the mixed linear
term. For the normal component only order at least two is needed. -/
theorem lemma_4_1_formal_proof {k : Type*} [Field k] {m : ℕ}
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
      ∀ i, MvPowerSeries.subst S (W (some i)) = PowerSeries.C (lam i) • W (some i) := by
  have h : ∀ o, 2 ≤ (S o - (o.elim (0 : PowerSeries k) fun i ↦ PowerSeries.C (lam i)) • X o).order := by
    rintro (_|i)
    · simpa using hu
    · exact hz i
  choose w hw hlin using change_one hlam h
  let W : Option (Fin m) → MvPowerSeries (Option (Fin m)) (PowerSeries k) :=
    fun o ↦ o.elim (X none) w
  have hW : ∀ i, 2 ≤ (W i - X i).order := by
    rintro (_|i)
    · simp [W]
    · exact hw i
  obtain ⟨U, hU, hleft, hright⟩ := invert_coordinates hW
  have hU0 : U none = X none := by
    have hu' : ∀ i, 2 ≤ (U i - (1 : PowerSeries k) • X i).order := by simpa using hU
    have hsub := hasSubst_of_constantCoeff_zero (vanish_constant hu')
    exact (subst_X hsub none).symm.trans (hright none)
  exact ⟨W, U, rfl, hU0, hW, hU, hleft, hright, hlin⟩

end DMLPoly
