-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DMLPoly.Defs
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Finsupp.Encodable
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Data.Rat.Encodable
import Mathlib.Algebra.CharZero.Infinite

/-!
# The coefficient exceptional set

Enumerate nonzero rational polynomial relations in the coefficient coordinates.
The top monomial survives off this union, so the resulting polynomial map has
exactly the requested degree.
-/

public section

namespace DMLPoly

open MvPolynomial

private theorem rational_equation {ι : Type} (p : MvPolynomial ι ℚ) (hp : p ≠ 0) :
    IsProperClosed {c : ι → ℂ | aeval c p = 0} := by
  let q := MvPolynomial.map (algebraMap ℚ ℂ) p
  have he (c : ι → ℂ) : eval c q = aeval c p := by rw [aeval_def, ← eval_map]
  constructor
  · refine ⟨{q}, ?_⟩
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, he]
  · intro h
    have hq : q = 0 := by
      apply MvPolynomial.funext
      intro c
      rw [he, map_zero]
      exact Set.eq_univ_iff_forall.mp h c
    exact hp (MvPolynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
      (hq.trans (map_zero _).symm))

/-- The exceptional set is independent of the starting point and target. -/
theorem sec1_exceptional_set_proof (ι : Type) [Fintype ι] :
    ∃ p : ℕ → MvPolynomial ι ℚ, (∀ i, p i ≠ 0) ∧
      (∀ i, IsProperClosed {c : ι → ℂ | aeval c (p i) = 0}) ∧
      {c : ι → ℂ | ¬ AlgebraicIndependent ℚ c} = ⋃ i, {c : ι → ℂ | aeval c (p i) = 0} := by
  have : Countable (MvPolynomial ι ℚ) :=
    Countable.of_equiv ((ι →₀ ℕ) →₀ ℚ) AddMonoidAlgebra.coeffEquiv.symm
  have : Nonempty {p : MvPolynomial ι ℚ // p ≠ 0} := ⟨1, one_ne_zero⟩
  obtain ⟨p, hp⟩ := exists_surjective_nat {p : MvPolynomial ι ℚ // p ≠ 0}
  refine ⟨fun i ↦ (p i).val, fun i ↦ (p i).property,
    fun i ↦ rational_equation _ (p i).property, ?_⟩
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro h
    rw [algebraicIndependent_iff] at h
    push Not at h
    obtain ⟨q, hq, hn⟩ := h
    obtain ⟨i, hi⟩ := hp ⟨q, hn⟩
    exact ⟨i, by rw [hi]; exact hq⟩
  · rintro ⟨i, hi⟩ hc
    exact (p i).property (hc.eq_zero_of_aeval_eq_zero _ hi)

variable {n d : ℕ}

private noncomputable def exponentOf (e : Exponent n d) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ (e.val i).val

private theorem exp_inj : Function.Injective (exponentOf (n := n) (d := d)) := by
  intro e f h
  exact Subtype.ext (_root_.funext fun i ↦ Fin.ext (DFunLike.congr_fun h i))

private theorem expand_term (e : Exponent n d) (c : ℂ) :
    C c * expMonomial e = monomial (exponentOf e) c := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rfl

private theorem total_weight (e : Exponent n d) :
    ((exponentOf e).sum fun _ i ↦ i) = ∑ i, (e.val i).val :=
  Finsupp.sum_fintype _ _ fun _ ↦ rfl

private theorem read_coeff (c : CoeffIndex n d → ℂ) (i : Fin n) (e : Exponent n d) :
    (tupleOfCoeffs c i).coeff (exponentOf e) = c (i, e) := by
  rw [tupleOfCoeffs, coeff_sum]
  simp only [expand_term, coeff_monomial, exp_inj.eq_iff, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

private theorem exact_degree (hn : 1 ≤ n) (c : CoeffIndex n d → ℂ)
    (hc : AlgebraicIndependent ℚ c) : HasDegreeExactly (tupleOfCoeffs c) d := by
  have hu (i : Fin n) : (tupleOfCoeffs c i).totalDegree ≤ d := by
    apply totalDegree_finsetSum_le
    intro e _
    rw [expand_term]
    exact (totalDegree_monomial_le _ _).trans ((total_weight e).le.trans e.property)
  let i : Fin n := ⟨0,hn⟩
  let e : Exponent n d := ⟨fun j ↦ if j = i then ⟨d, by omega⟩ else 0, by simp [apply_ite Fin.val]⟩
  refine ⟨hu, i, le_antisymm (hu i) ?_⟩
  have hs : exponentOf e ∈ (tupleOfCoeffs c i).support := by
    rw [mem_support_iff, read_coeff]
    exact hc.ne_zero _
  have hl := le_totalDegree hs
  rw [total_weight] at hl
  simpa [e, apply_ite Fin.val] using hl

/-- Reduction to algebraically independent coefficients, with degree preserved. -/
theorem thmA_of_alg_indep_proof (n d : ℕ) (hn : 1 ≤ n) (hd : 2 ≤ d) (h : ThmAAlgIndep n d) :
    ThmA n d := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨p, _, hp, he⟩ := sec1_exceptional_set_proof (CoeffIndex n (2 + r))
  refine ⟨fun i ↦ {c | aeval c (p i) = 0}, hp, ?_⟩
  intro c hc
  rw [← he] at hc
  have hi : AlgebraicIndependent ℚ c := by_contra fun h' ↦ hc h'
  exact ⟨exact_degree hn c hi, h c hi⟩

end DMLPoly
