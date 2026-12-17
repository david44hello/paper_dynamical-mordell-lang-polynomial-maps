-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DMLPoly.Defs
public import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.PiTopology
import DMLPoly.Proofs.Linearize

/-!
# Evaluating the linearizing coordinates on the residue ball

For a fixed coefficient only a finite box of exponent vectors can contribute.
This identifies the coefficient formula with the convergent evaluation homomorphism,
so the two formal inverse identities hold at every point of the ball.
-/

public section

namespace DMLPoly

open MvPowerSeries
open scoped MvPowerSeries.WithPiTopology PowerSeries.WithPiTopology

variable {σ : Type*}

section
variable {R T : Type*} [CommRing R] [CommRing T] [Algebra R T] [UniformSpace T]

/-- Use the discrete uniformity on the *source* coefficient ring, retaining the given
uniformity on the target. The two rings will have the same underlying type. -/
private noncomputable def evaluate (x : σ → T) (f : MvPowerSeries σ R) : T :=
  let : UniformSpace R := ⊥
  eval₂ (algebraMap R T) x f

private theorem evaluate_X (x : σ → T) (i : σ) : evaluate x (X (R := R) i) = x i := by
  let : UniformSpace R := ⊥
  exact eval₂_X (φ := algebraMap R T) (a := x) i

variable [T2Space T] [CompleteSpace T] [IsUniformAddGroup T]
    [IsTopologicalRing T] [IsLinearTopology T T]

private theorem evaluate_sum {x : σ → T} (hx : HasEval x) (f : MvPowerSeries σ R) :
    HasSum (fun d : σ →₀ ℕ ↦ algebraMap R T (coeff d f) * d.prod (fun i r ↦ x i ^ r))
      (evaluate x f) := by
  let : UniformSpace R := ⊥
  exact hasSum_eval₂ (φ := algebraMap R T) continuous_of_discreteTopology hx f

private theorem evaluate_comp {x : σ → T} (hx : HasEval x)
    {S : σ → MvPowerSeries σ R} (hS : HasSubst S) (f : MvPowerSeries σ R) :
    evaluate x (subst S f) = evaluate (fun i ↦ evaluate x (S i)) f := by
  let : UniformSpace R := ⊥
  exact eval₂_subst hS hx f

end

variable {k : Type*} [Field k] [Fintype σ] [DecidableEq σ]
variable {x : σ → PowerSeries k}

private theorem outside (hx : ∀ i, PowerSeries.constantCoeff (x i) = 0)
    (c : PowerSeries k) {e : σ →₀ ℕ} {N : ℕ} (he : e ∉ boundedExps σ N) :
    PowerSeries.coeff N (c * ∏ i, x i ^ e i) = 0 := by
  have h : ∃ i, N < e i := by
    by_contra! h
    apply he
    refine Finset.mem_map.mpr ⟨Finsupp.equivFunOnFinite e, Fintype.mem_piFinset.mpr ?_, ?_⟩
    · exact fun i ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (h i))
    · exact Finsupp.equivFunOnFinite.symm_apply_apply e
  obtain ⟨i, hi⟩ := h
  refine (PowerSeries.X_pow_dvd_iff (n := e i)).mp ?_ _ hi
  exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr (hx i)) _).trans
    (Finset.dvd_prod_of_mem (fun t ↦ x t ^ e t) (Finset.mem_univ i))) _

section

variable [UniformSpace k] [DiscreteUniformity k]

omit [DecidableEq σ] [DiscreteUniformity k] in
private theorem in_ball (hx : ∀ i, PowerSeries.constantCoeff (x i) = 0) : HasEval x :=
  ⟨fun i ↦ PowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (hx i),
    by simp⟩

private theorem psEval_eq (hx : ∀ i, PowerSeries.constantCoeff (x i) = 0)
    (f : MvPowerSeries σ (PowerSeries k)) : psEval f x = evaluate x f := by
  have hs := evaluate_sum (in_ball hx) f
  apply PowerSeries.ext
  intro N
  have hN := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff k).mp hs N
  simp_rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)] at hN
  rw [psEval, PowerSeries.coeff_mk]
  refine HasSum.unique ?_ hN
  exact hasSum_sum_of_ne_finset_zero (fun e he ↦ outside hx (MvPowerSeries.coeff e f) he)

end


/-- The explicit coefficient formula gives the sum of the series for the π-adic
topology, i.e., the coefficientwise topology with discrete residue field. -/
theorem psEval_hasSum [UniformSpace k] [DiscreteUniformity k]
    (hx : ∀ i, PowerSeries.constantCoeff (x i) = 0)
    (f : MvPowerSeries σ (PowerSeries k)) :
    HasSum (fun e : σ →₀ ℕ ↦ coeff e f * ∏ i, x i ^ e i) (psEval f x) := by
  rw [psEval_eq hx]
  have hs := evaluate_sum (in_ball hx) f
  simp_rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)] at hs
  exact hs

private theorem psEval_X (hx : ∀ i, PowerSeries.constantCoeff (x i) = 0) (i : σ) :
    psEval (X i) x = x i := by
  let : UniformSpace k := ⊥
  rw [psEval_eq hx]
  exact evaluate_X x i

private theorem psEval_smul (hx : ∀ i, PowerSeries.constantCoeff (x i) = 0)
    (c : PowerSeries k) (f : MvPowerSeries σ (PowerSeries k)) :
    psEval (c • f) x = c * psEval f x := by
  let : UniformSpace k := ⊥
  have hs := (psEval_hasSum hx f).mul_left c
  refine HasSum.unique ?_ hs
  simpa only [map_smul, smul_eq_mul, mul_assoc] using psEval_hasSum hx (c • f)

private theorem psEval_ball
    {f : MvPowerSeries σ (PowerSeries k)} (hf : constantCoeff f = 0) :
    PowerSeries.constantCoeff (psEval f x) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, psEval, PowerSeries.coeff_mk]
  apply Finset.sum_eq_zero
  intro d hd
  obtain ⟨g,hg,rfl⟩ := Finset.mem_map.mp hd
  have h0 : g = 0 := by
    funext i
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Finset.mem_range.mp
      (Fintype.mem_piFinset.mp hg i)))
  have he : Finsupp.equivFunOnFinite.symm g = 0 := by rw [h0]; ext; rfl
  change PowerSeries.coeff 0 (coeff (Finsupp.equivFunOnFinite.symm g) f * _) = 0
  rw [he, coeff_zero_eq_constantCoeff_apply, hf, zero_mul, map_zero]

/-- Formal composition agrees with evaluation on the whole residue ball. -/
theorem psEval_subst (hx : ∀ i, PowerSeries.constantCoeff (x i) = 0)
    {S : σ → MvPowerSeries σ (PowerSeries k)} (hS : ∀ i, constantCoeff (S i) = 0)
    (f : MvPowerSeries σ (PowerSeries k)) :
    psEval (subst S f) x = psEval f (fun i ↦ psEval (S i) x) := by
  let : UniformSpace k := ⊥
  have hmem (i) := psEval_ball (x := x) (hS i)
  rw [psEval_eq hx, psEval_eq hmem, evaluate_comp (in_ball hx) (hasSubst_of_constantCoeff_zero hS)]
  simp_rw [psEval_eq hx]


omit [Fintype σ] [DecidableEq σ] in
private theorem linear_constant {f : MvPowerSeries σ (PowerSeries k)} (i : σ)
    (c : PowerSeries k) (h : 2 ≤ (f - c • X i).order) :
    constantCoeff f = 0 := by
  have h0 := one_le_order_iff_constCoeff_eq_zero.mp
    (le_trans (by decide : (1 : ℕ∞) ≤ 2) h)
  simpa [smul_eq_C_mul] using h0

/-- Lemma 4.1. Both formal inverse identities, the conjugacy equation for all
tangential components and their evaluations on the entire residue ball. -/
theorem lemma_4_1_proof {k : Type*} [Field k] {m : ℕ}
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
      (∀ i, MvPowerSeries.subst S (W (some i)) = PowerSeries.C (lam i) • W (some i)) ∧
      ∀ x : Option (Fin m) → PowerSeries k, (∀ i, PowerSeries.constantCoeff (x i) = 0) →
        (∀ i, PowerSeries.constantCoeff (psEval (W i) x) = 0) ∧
        (∀ i, PowerSeries.constantCoeff (psEval (U i) x) = 0) ∧
        (∀ i, psEval (U i) (fun j ↦ psEval (W j) x) = x i) ∧
        (∀ i, psEval (W i) (fun j ↦ psEval (U j) x) = x i) ∧
        ∀ i, psEval (W (some i)) (fun j ↦ psEval (S j) x) =
          PowerSeries.C (lam i) * psEval (W (some i)) x := by
  obtain ⟨W,U,hW,hU,hwt,hut,hleft,hright,hlin⟩ := lemma_4_1_formal_proof lam hlam S hu hz
  refine ⟨W,U,hW,hU,hwt,hut,hleft,hright,hlin,?_⟩
  have hW0 (i) : constantCoeff (W i) = 0 :=
    linear_constant i 1 (by simpa using hwt i)
  have hU0 (i) : constantCoeff (U i) = 0 :=
    linear_constant i 1 (by simpa using hut i)
  have hS0 (o) : constantCoeff (S o) = 0 := by
    cases o with
    | none =>
      exact one_le_order_iff_constCoeff_eq_zero.mp (le_trans (by decide : (1 : ℕ∞) ≤ 2) hu)
    | some i => exact linear_constant (some i) (PowerSeries.C (lam i)) (hz i)
  intro x hx
  refine ⟨fun i ↦ psEval_ball (hW0 i), fun i ↦ psEval_ball (hU0 i), ?_, ?_, ?_⟩
  · intro i
    rw [← psEval_subst hx hW0, hleft, psEval_X hx]
  · intro i
    rw [← psEval_subst hx hU0, hright, psEval_X hx]
  · intro i
    rw [← psEval_subst hx hS0, hlin, psEval_smul hx]

end DMLPoly
