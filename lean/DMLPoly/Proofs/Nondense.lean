-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DMLPoly.Defs
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.NoetherianSpace
import Mathlib.Dynamics.PeriodicPts.Lemmas
import DMLPoly.Proofs.Tail
import DMLPoly.Proofs.Orbit
import DMLPoly.Proofs.Assembly

/-!
# The nondense case of Lemma 2.2

Assume the dimension bound on proper irreducible periodic closed sets.
For a nondense orbit its stabilized tail has finitely many components,
permuted by the map. A residue class of times stays in one such component.
-/

public section

namespace DMLPoly

open Function TopologicalSpace

/-- In a Noetherian irreducible space of dimension at most one in which
points are closed, a proper closed set is finite. -/
private theorem finite_on_curve {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    [NoetherianSpace Y] [IrreducibleSpace Y] (h : topologicalKrullDim Y ≤ 1)
    (Z : Set Y) (hZ : IsClosed Z) (hne : Z ≠ Set.univ) : Z.Finite := by
  obtain ⟨S, hfin, hcl, hir, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  refine hfin.sUnion fun D hD ↦ Set.Subsingleton.finite ?_
  intro x hx y hy
  by_contra hxy
  let P : IrreducibleCloseds Y := ⟨{x}, isIrreducible_singleton, isClosed_singleton⟩
  let C : IrreducibleCloseds Y := ⟨D, hir D hD, hcl D hD⟩
  let T : IrreducibleCloseds Y := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩
  have hPC : P < C := by
    refine lt_of_le_not_ge (show ({x} : Set Y) ⊆ D from Set.singleton_subset_iff.mpr hx) ?_
    intro hle
    exact hxy (Set.mem_singleton_iff.mp (hle hy)).symm
  have hCT : C < T := by
    refine lt_of_le_not_ge (show D ⊆ Set.univ from Set.subset_univ _) ?_
    intro hle
    exact hne (Set.eq_univ_of_univ_subset (Set.Subset.trans hle (Set.subset_sUnion_of_mem hD)))
  have hT : Order.height T ≤ 1 := WithBot.coe_le_coe.mp ((Order.height_le_krullDim T).trans h)
  have hC : 1 ≤ Order.height C := le_add_self.trans (Order.height_add_one_le hPC)
  have hbad : (1 : ℕ∞) + 1 ≤ 1 :=
    (add_le_add_left hC 1).trans ((Order.height_add_one_le hCT).trans hT)
  exact (by decide : ¬ ((1 : ℕ∞) + 1 ≤ 1)) hbad

private theorem finite_inter {X : Type*} [TopologicalSpace X] [T1Space X] [NoetherianSpace X]
    {C Z : Set X} (hC : IsIrreducible C) (hd : topologicalKrullDim C ≤ 1)
    (hZ : IsClosed Z) (hn : ¬ C ⊆ Z) : (C ∩ Z).Finite := by
  have : IrreducibleSpace C := Subtype.irreducibleSpace hC
  have hne : (Subtype.val : C → X) ⁻¹' Z ≠ Set.univ := by
    intro he
    apply hn
    exact fun x hx ↦ Set.eq_univ_iff_forall.mp he ⟨x,hx⟩
  have hf := finite_on_curve hd _ (hZ.preimage continuous_subtype_val) hne
  exact (hf.image Subtype.val).subset fun x hx ↦ ⟨⟨x,hx.1⟩, hx.2, rfl⟩

private theorem component_period {X : Type*} (g : X → X) {S : Set (Set X)} (hf : S.Finite)
    (hperm : Set.BijOn (Set.image g) S S) {C : Set X} (hC : C ∈ S) :
    ∃ b : ℕ, 0 < b ∧ IsPeriodicPt (Set.image g) b C := by
  have := hf.to_subtype
  let e := hperm.equiv (Set.image g)
  obtain ⟨b,hb,h⟩ := mem_periodicPts.mp (e.injective.mem_periodicPts ⟨C,hC⟩)
  have he : Semiconj (Subtype.val : S → Set X) e (Set.image g) := fun _ ↦ rfl
  exact ⟨b,hb,h.map he⟩

private theorem tail_component {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    (g : X → X) (hg : Continuous g) (hgc : IsClosedMap g) (x : X)
    (hx : ¬ Dense (orbit g x)) :
    ∃ (m b : ℕ) (C : Set X), 0 < b ∧ g^[m] x ∈ C ∧ IsPeriodicPt (Set.image g) b C ∧
      ∀ r : ℕ, IsClosed ((Set.image g)^[r] C) ∧ IsIrreducible ((Set.image g)^[r] C) ∧
        (Set.image g)^[r] C ≠ Set.univ := by
  obtain ⟨m,_,_,hperm⟩ := lemma_2_2_tail_closures_proof g hg hgc x
  let T := closure (orbit g (g^[m] x))
  have hT : T ≠ Set.univ := by
    intro he
    apply hx
    rw [dense_iff_closure_eq]
    have hsub : T ⊆ closure (orbit g x) := tail_closure_antitone g x (Nat.zero_le m)
    exact Set.eq_univ_of_univ_subset (he ▸ hsub)
  have hm : g^[m] x ∈ T := subset_closure (show g^[m] x ∈ orbit g (g^[m] x) from ⟨0,rfl⟩)
  obtain ⟨S,hf,hcl,hir,he⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (show IsClosed T from isClosed_closure)
  have hsub : componentsIn T ⊆ S := he.symm ▸ componentsIn_subset_cover hf hcl hir
  have hcov : T ⊆ ⋃₀ componentsIn T := by rw [he]; exact subset_sUnion_componentsIn hf hcl hir
  obtain ⟨C,hC,hmC⟩ := hcov hm
  obtain ⟨b,hb,hper⟩ := component_period g (hf.subset hsub) hperm hC
  refine ⟨m,b,C,hb,hmC,hper,fun r ↦ ?_⟩
  have hmem : (Set.image g)^[r] C ∈ componentsIn T := hperm.mapsTo.iterate r hC
  refine ⟨hcl _ (hsub hmem), hmem.1.1, ?_⟩
  intro eq
  exact hT (Set.eq_univ_of_univ_subset (eq ▸ hmem.1.2))


private theorem phase_mem {X : Type*} (g : X → X) {x : X} {C : Set X} {m b : ℕ}
    (hm : g^[m] x ∈ C) (hper : IsPeriodicPt (Set.image g) b C) (r k : ℕ) :
    g^[m + r + b*k] x ∈ (Set.image g)^[r] C := by
  have hfix : g^[b*k] '' C = C := by
    rw [Set.image_iterate_eq]
    exact hper.trans_dvd (Nat.dvd_mul_right b k)
  have hsub : g^[b*k] (g^[m] x) ∈ C := hfix ▸ Set.mem_image_of_mem _ hm
  rw [show m + r + b*k = r + (b*k + m) by omega, iterate_add_apply, iterate_add_apply,
    ← Set.image_iterate_eq]
  exact Set.mem_image_of_mem _ hsub

/-- Lemma 2.2, nondense case reduced to the dimension bound on proper periodic
irreducible closed sets. No smoothness of those sets is required. -/
theorem lemma_2_2_nondense_proof {X : Type*} [TopologicalSpace X] [T1Space X]
    [TopologicalSpace.NoetherianSpace X] (g : X → X) (hg : Continuous g) (hgc : IsClosedMap g)
    (hdim : ∀ C : Set X, IsClosed C → IsIrreducible C → C ≠ Set.univ →
      (∃ b : ℕ, 0 < b ∧ g^[b] '' C = C) → topologicalKrullDim C ≤ 1)
    (x : X) (hx : ¬ Dense (orbit g x)) (Z : Set X) (hZ : IsClosed Z) :
    IsFiniteUnionAP (returnSet g x Z) := by
  rcases (orbit g x).finite_or_infinite with hf|hi
  · exact sec1_finite_orbit_proof g x hf Z
  have hinj := sec1_iterates_distinct_proof g x hi
  obtain ⟨m,b,C,hb,hm,hper,hphase⟩ := tail_component g hg hgc x hx
  refine sec4_4_assembly_proof (returnSet g x Z) m b hb (fun _ ↦ Unit)
    (fun r _ k ↦ g^[m + r + b*k] x ∈ Z) (fun _ _ _ ↦ ⟨fun h _ ↦ h, fun h ↦ h ()⟩) ?_
  intro r _ _
  let T := (Set.image g)^[r] C
  have hmem (k : ℕ) : g^[m + r + b*k] x ∈ T := phase_mem g hm hper r k
  by_cases ht : T ⊆ Z
  · exact Or.inl fun k ↦ ht (hmem k)
  right
  obtain ⟨hcl,hir,hproper⟩ := hphase r
  have hreturn : g^[b] '' T = T := by
    rw [Set.image_iterate_eq]
    exact hper.apply_iterate r
  have hfin := finite_inter hir (hdim T hcl hir hproper ⟨b,hb,hreturn⟩) hZ ht
  let v (k : ℕ) := g^[m + r + b*k] x
  have hv : Injective v := by
    intro s t h
    exact Nat.mul_left_cancel hb (Nat.add_left_cancel (hinj h))
  exact (hfin.preimage hv.injOn).subset fun k hk ↦ ⟨hmem k, hk⟩

end DMLPoly
