-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DMLPoly.Defs
public import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Fixed points of coordinatewise powering

Each fixed projective point has a representative fixed in affine space. The choices
of such a representative differ precisely by a (d - 1)-st root of unity.
-/

public section

namespace DMLPoly

open Projectivization

private theorem add_origin {α : Type*} [Zero α] (P : α → Prop) (hP : P 0)
    (hfin : Finite {x : α // P x ∧ x ≠ 0}) :
    Nat.card {x : α // P x} = Nat.card {x : α // P x ∧ x ≠ 0} + 1 := by
  let f : Option {x : α // P x ∧ x ≠ 0} → {x : α // P x}
    | none => ⟨0,hP⟩
    | some x => ⟨x.val, x.property.1⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro (_ | x) (_ | y) h
      · rfl
      · exact (y.property.2 (congrArg Subtype.val h).symm).elim
      · exact (x.property.2 (congrArg Subtype.val h)).elim
      · exact congrArg some (Subtype.ext (congrArg (fun v : {x // P x} ↦ v.val) h))
    · rintro ⟨x,hx⟩
      by_cases h : x = 0
      · exact ⟨none, Subtype.ext h.symm⟩
      · exact ⟨some ⟨x,hx,h⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Finite.card_option]

private abbrev Scalar (d : ℕ) := {z : ℂ // z ^ d = z ∧ z ≠ 0}

private theorem scalar_card {d : ℕ} (hd : 2 ≤ d) : Nat.card (Scalar d) = d - 1 := by
  have hp : 0 < d - 1 := by omega
  let : NeZero (d - 1) := ⟨hp.ne'⟩
  have h (x : ℂ) : x ∈ Polynomial.nthRoots (d-1) (1 : ℂ) ↔ x ^ d = x ∧ x ≠ 0 := by
    rw [Polynomial.mem_nthRoots hp, ← pow_sub_one_mul (by omega : d ≠ 0)]
    constructor
    · intro he
      refine ⟨by rw [he, one_mul], ?_⟩
      rintro rfl
      rw [zero_pow hp.ne'] at he
      exact zero_ne_one he
    · rintro ⟨h₁, h₂⟩
      exact mul_right_cancel₀ h₂ (h₁.trans (one_mul x).symm)
  let e : rootsOfUnity (d-1) ℂ ≃ Scalar d :=
    (rootsOfUnityEquivNthRoots ℂ (d-1)).trans (Equiv.subtypeEquivRight h)
  exact (Nat.card_congr e).symm.trans (Complex.card_rootsOfUnity _)

private abbrev Vectors (n d : ℕ) :=
  {v : Fin n → ℂ // (∀ i, v i ^ d = v i) ∧ v ≠ 0}

private theorem vector_card (n : ℕ) {d : ℕ} (hd : 2 ≤ d) :
    Nat.card (Vectors n d) = d ^ n - 1 := by
  have hs : Finite (Scalar d) := Nat.finite_of_card_ne_zero (by rw [scalar_card hd]; omega)
  have hs' : Nat.card {x : ℂ // x ^ d = x} = d := by
    rw [add_origin (fun x : ℂ ↦ x ^ d = x) (zero_pow (by omega : d ≠ 0)) hs, scalar_card hd]
    omega
  let P (v : Fin n → ℂ) : Prop := ∀ i, v i ^ d = v i
  have hvec : Nat.card {v // P v} = d ^ n := by
    let e : {v // P v} ≃ (Fin n → {x : ℂ // x ^ d = x}) :=
      Equiv.subtypePiEquivPi (β := fun _ : Fin n ↦ ℂ) (p := fun _ x ↦ x ^ d = x)
    rw [Nat.card_congr e, Nat.card_fun, hs', Nat.card_fin]
  have : Finite {v // P v} := Nat.finite_of_card_ne_zero
    (by rw [hvec]; exact pow_ne_zero _ (by omega))
  have hf : Finite (Vectors n d) :=
    Finite.of_injective (fun v ↦ (⟨v.val, v.property.1⟩ : {v // P v}))
      fun _ _ h ↦ Subtype.ext (congrArg (fun v : {x // P x} ↦ v.val) h)
  rw [← hvec, add_origin P (fun _ ↦ zero_pow (by omega : d ≠ 0)) hf, Nat.add_sub_cancel]

private abbrev Directions (n d : ℕ) :=
  {p : Projectivization ℂ (Fin n → ℂ) // ∃ μ : ℂ, (fun i => p.rep i ^ d) = μ • p.rep}

private theorem normalize {n d : ℕ} (hd : 2 ≤ d) (p : Directions n d) :
    ∃ v : Vectors n d, mk ℂ v.val v.property.2 = p.val := by
  obtain ⟨μ, hμ⟩ := p.property
  have hm : μ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hμ
    apply p.val.rep_nonzero
    ext i
    exact by_contra fun h ↦ pow_ne_zero d h (congrFun hμ i)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq μ⁻¹ (by omega : 0 < d-1)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega : d-1 ≠ 0)] at ha
    exact inv_ne_zero hm ha.symm
  have hv : a • p.val.rep ≠ 0 := smul_ne_zero ha0 p.val.rep_nonzero
  have hfix (i) : (a • p.val.rep) i ^ d = (a • p.val.rep) i := by
    have hi : p.val.rep i ^ d = μ * p.val.rep i := congrFun hμ i
    rw [Pi.smul_apply, smul_eq_mul, mul_pow, hi, ← pow_sub_one_mul (by omega : d ≠ 0) a,
      ha, mul_comm μ⁻¹ a, mul_assoc, inv_mul_cancel_left₀ hm]
  refine ⟨⟨_, hfix, hv⟩, ?_⟩
  exact ((mk_eq_mk_iff' ℂ _ _ _ p.val.rep_nonzero).mpr ⟨a,rfl⟩).trans (mk_rep _)


private noncomputable def scaleFixed {n d : ℕ} (v : Vectors n d) (a : Scalar d) : Vectors n d :=
  ⟨a.val • v.val, fun i ↦ by
    rw [Pi.smul_apply, smul_eq_mul, mul_pow, a.property.1, v.property.1],
    smul_ne_zero a.property.2 v.property.2⟩

private theorem scalar_of_fixed {n d : ℕ} (v w : Vectors n d) (a : ℂ)
    (ha : a • v.val = w.val) : a ^ d = a ∧ a ≠ 0 := by
  constructor
  · apply smul_left_injective ℂ v.property.2
    change a ^ d • v.val = a • v.val
    rw [ha]
    ext i
    calc
      _ = (a • v.val) i ^ d := by
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, v.property.1]
      _ = w.val i := by rw [ha, w.property.1]
  · rintro rfl
    exact w.property.2 (ha.symm.trans (zero_smul _ _))

private theorem vector_direction {n d : ℕ} (hd : 2 ≤ d) (v : Vectors n d) :
    ∃ μ : ℂ, (fun i => (mk ℂ v.val v.property.2).rep i ^ d) =
      μ • (mk ℂ v.val v.property.2).rep := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℂ _ v.property.2
  change (a : ℂ) • v.val = _ at ha
  refine ⟨(a : ℂ) ^ (d-1), ?_⟩
  rw [← ha]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, v.property.1, ← mul_assoc]
  rw [pow_sub_one_mul (by omega : d ≠ 0)]

private theorem scale_bijective {n d : ℕ} (hd : 2 ≤ d) (v : Directions n d → Vectors n d)
    (hv : ∀ p, mk ℂ (v p).val (v p).property.2 = p.val) :
    Function.Bijective (fun pa : Directions n d × Scalar d ↦ scaleFixed (v pa.1) pa.2) := by
  have hclass (p : Directions n d) (a : Scalar d) :
      mk ℂ (scaleFixed (v p) a).val (scaleFixed (v p) a).property.2 = p.val :=
    ((mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨a.val, rfl⟩).trans (hv p)
  constructor
  · rintro ⟨p,a⟩ ⟨q,b⟩ h
    change scaleFixed (v p) a = scaleFixed (v q) b at h
    have hpq : p = q := by
      apply Subtype.ext
      rw [← hclass p a, ← hclass q b, h]
    subst q
    have hab : a = b :=
      Subtype.ext (smul_left_injective ℂ (v p).property.2 (Subtype.ext_iff.mp h))
    rw [hab]
  · intro w
    let p : Directions n d := ⟨_, vector_direction hd w⟩
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ℂ w.val (v p).val w.property.2 (v p).property.2).mp
      (hv p).symm
    exact ⟨(p, ⟨a, scalar_of_fixed (v p) w a ha⟩), Subtype.ext ha⟩

/-- Count nonzero fixed vectors and divide by the number representing each fixed line. -/
theorem sec1_1_powering_fixed_count_proof (n d : ℕ) (hd : 2 ≤ d) :
    Nat.card {p : Projectivization ℂ (Fin n → ℂ) //
      ∃ μ : ℂ, (fun i => p.rep i ^ d) = μ • p.rep} = (d ^ n - 1) / (d - 1) := by
  choose v hv using normalize (n := n) hd
  have h := Nat.card_congr (Equiv.ofBijective _ (scale_bijective hd v hv))
  rw [Nat.card_prod, scalar_card hd, vector_card n hd] at h
  rw [← h, Nat.mul_div_cancel _ (by omega : 0 < d - 1)]

end DMLPoly
