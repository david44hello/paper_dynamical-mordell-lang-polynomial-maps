-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DMLPoly.Defs
public import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Order
import DMLPoly.Proofs.LinearizeEval
import DMLPoly.Proofs.Leading

/-!
# Returns along a nonlinear orbit in the residue ball

The normal coordinate does not change under tangential linearization. Its growth
follows from divisibility in the series ring. Pulling an arbitrary equation back
by the inverse change of coordinates then brings it under Lemma 4.2.
-/

public section

namespace DMLPoly

open MvPowerSeries
open scoped MvPowerSeries.WithPiTopology PowerSeries.WithPiTopology

variable {k : Type*} [Field k] {σ : Type*} [Fintype σ] [DecidableEq σ]

private theorem evaluation_map {x : σ → PowerSeries k}
    (hx : ∀ i, PowerSeries.constantCoeff (x i) = 0) :
    ∃ φ : MvPowerSeries σ (PowerSeries k) →+* PowerSeries k,
      (∀ f, psEval f x = φ f) ∧ (∀ i, φ (X i) = x i) ∧
      ∀ f, constantCoeff f = 0 → PowerSeries.constantCoeff (φ f) = 0 := by
  let : UniformSpace k := ⊥
  have he : HasEval x :=
    ⟨fun i ↦ PowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (hx i),
      by simp⟩
  have hc : Continuous (RingHom.id (PowerSeries k)) := continuous_id
  let φ := MvPowerSeries.eval₂Hom hc he
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro f
    have hs := MvPowerSeries.hasSum_eval₂ hc he f
    simp_rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)] at hs
    change psEval f x = (MvPowerSeries.eval₂Hom hc he) f
    rw [coe_eval₂Hom]
    exact (psEval_hasSum hx f).unique hs
  · intro i
    unfold φ
    rw [coe_eval₂Hom, eval₂_X]
  · intro f hf
    have hnil : IsTopologicallyNilpotent f :=
      MvPowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero hf
    have hcont : Continuous φ := by
      unfold φ
      rw [coe_eval₂Hom]
      exact continuous_eval₂ hc he
    have hnil' : IsTopologicallyNilpotent (φ f) := hnil.map hcont
    exact isNilpotent_iff_eq_zero.mp
      ((PowerSeries.WithPiTopology.isTopologicallyNilpotent_iff_constantCoeff_isNilpotent _).mp hnil')

omit [Fintype σ] [DecidableEq σ] in
private theorem vanishing_linear {f : MvPowerSeries σ (PowerSeries k)} (i : σ)
    (c : PowerSeries k) (h : 2 ≤ (f - c • X i).order) :
    constantCoeff f = 0 := by
  have h0 := one_le_order_iff_constCoeff_eq_zero.mp
    (le_trans (by decide : (1 : ℕ∞) ≤ 2) h)
  simpa [smul_eq_C_mul] using h0

variable {m D : ℕ} {S : Option (Fin m) → MvPowerSeries (Option (Fin m)) (PowerSeries k)}
    {x : ℕ → Option (Fin m) → PowerSeries k}

private theorem normal_order (hD : 2 ≤ D) (hu : X none ^ D ∣ S none) :
    2 ≤ (S none).order := by
  obtain ⟨g, hg⟩ := hu
  rw [hg]
  have hd : (2 : ℕ∞) ≤ D := by exact_mod_cast hD
  exact hd.trans (((le_order_pow_of_constantCoeff_eq_zero D (constantCoeff_X none)).trans
    le_self_add).trans le_order_mul)

private theorem orbit_ball (hzero : ∀ i, constantCoeff (S i) = 0)
    (hx : ∀ i, PowerSeries.constantCoeff (x 0 i) = 0)
    (hs : ∀ j i, x (j + 1) i = psEval (S i) (x j)) :
    ∀ j i, PowerSeries.constantCoeff (x j i) = 0 := by
  intro j
  induction j with
  | zero => exact hx
  | succ j ih =>
    obtain ⟨φ, hφ, _, hφ0⟩ := evaluation_map ih
    intro i
    rw [hs, hφ]
    exact hφ0 _ (hzero i)

private theorem normal_growth (hu : X none ^ D ∣ S none)
    (hb : ∀ j i, PowerSeries.constantCoeff (x j i) = 0)
    (hs : ∀ j i, x (j + 1) i = psEval (S i) (x j)) (j : ℕ) :
    ((D ^ j : ℕ) : ℕ∞) * (x 0 none).order ≤ (x j none).order := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨g,hg⟩ := hu
    obtain ⟨φ,hφ,hX,_⟩ := evaluation_map (hb j)
    rw [hs, hφ, hg, map_mul, map_pow, hX, PowerSeries.order_mul, PowerSeries.order_pow,
      nsmul_eq_mul, pow_succ', Nat.cast_mul, mul_assoc]
    exact (mul_le_mul_right ih _).trans le_self_add

/-- On an actual orbit of the nonlinear return (15), the zero set of each
equation is either the whole orbit in time or finite, given Lech's theorem. -/
theorem sec4_4_local_return_proof {k : Type*} [Field k] [CharZero k]
    (hSML : SkolemMahlerLech k) {m D : ℕ} (hD : 2 ≤ D)
    (lam : Fin m → k) (hlam : MultIndep lam)
    (S : Option (Fin m) → MvPowerSeries (Option (Fin m)) (PowerSeries k))
    (hu : MvPowerSeries.X none ^ D ∣ S none)
    (hz : ∀ i, 2 ≤ (S (some i) - PowerSeries.C (lam i) • MvPowerSeries.X (some i)).order)
    (x : ℕ → Option (Fin m) → PowerSeries k)
    (hx : ∀ i, PowerSeries.constantCoeff (x 0 i) = 0)
    (hs : ∀ j i, x (j + 1) i = psEval (S i) (x j))
    (hne : ∀ j, x j none ≠ 0)
    (Q : MvPowerSeries (Option (Fin m)) (PowerSeries k)) :
    (∀ j, psEval Q (x j) = 0) ∨ {j : ℕ | psEval Q (x j) = 0}.Finite := by
  have hnormal := normal_order hD hu
  have hzero : ∀ i, constantCoeff (S i) = 0 := by
    rintro (_|i)
    · exact one_le_order_iff_constCoeff_eq_zero.mp (le_trans (by decide : (1 : ℕ∞) ≤ 2) hnormal)
    · exact vanishing_linear (some i) (PowerSeries.C (lam i)) (hz i)
  have hb := orbit_ball hzero hx hs
  obtain ⟨W,U,hW,_,_,hU,_,_,_,hball⟩ := lemma_4_1_proof lam hlam S hnormal hz
  let w0 (i : Fin m) := psEval (W (some i)) (x 0)
  let u (j : ℕ) := x j none
  have hw0 (i : Fin m) : PowerSeries.constantCoeff (w0 i) = 0 :=
    (hball _ hx).1 (some i)
  have hiter (j : ℕ) (i : Fin m) :
      psEval (W (some i)) (x j) = PowerSeries.C (lam i ^ j) * w0 i := by
    induction j with
    | zero => simp [w0]
    | succ j ih =>
      have hstep := (hball _ (hb j)).2.2.2.2 i
      rw [show x (j+1) = _ from funext (hs j), hstep, ih, pow_succ', map_mul, mul_assoc]
  have horbit (j : ℕ) : linPoint lam w0 u j = fun i ↦ psEval (W i) (x j) := by
    funext i
    cases i with
    | none =>
      obtain ⟨φ,hφ,hX,_⟩ := evaluation_map (hb j)
      rw [hW, hφ, hX]; rfl
    | some i => exact (hiter j i).symm
  have hU0 (i) : constantCoeff (U i) = 0 :=
    vanishing_linear i 1 (by simpa using hU i)
  have htest (j : ℕ) :
      psEval (subst U Q) (linPoint lam w0 u j) = psEval Q (x j) := by
    obtain ⟨hw,_,hleft,_,_⟩ := hball _ (hb j)
    rw [horbit, psEval_subst hw hU0, funext hleft]
  have h := lemma_4_2_proof hSML lam hlam w0 hw0 u hne (fun j ↦ hb j none)
    hD (normal_growth hu hb hs) (subst U Q)
  simpa only [htest] using h

end DMLPoly
