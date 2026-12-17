-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DMLPoly.Defs
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Order.Preorder.Finite

/-! # Lemma 2.2: closures of orbit tails stabilize and their components are permuted -/

@[expose] public section

namespace DMLPoly
open MvPolynomial TopologicalSpace

/-! ## Orbit tails -/

theorem orbit_iterate_succ_subset {X : Type*} (g : X → X) (x : X) (m : ℕ) :
    orbit g (g^[m + 1] x) ⊆ orbit g (g^[m] x) := by
  rintro _ ⟨j, rfl⟩
  refine ⟨j + 1, ?_⟩
  show g^[j + 1] (g^[m] x) = g^[j] (g^[m + 1] x)
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
    show j + 1 + m = j + (m + 1) by omega]

theorem image_orbit_tail {X : Type*} (g : X → X) (x : X) (m : ℕ) :
    g '' orbit g (g^[m] x) = orbit g (g^[m + 1] x) := by
  unfold orbit
  rw [← Set.range_comp]
  congr 1
  funext j
  simp only [Function.comp_apply]
  rw [← Function.iterate_succ_apply' g j, ← Function.iterate_add_apply,
    ← Function.iterate_add_apply, show j + 1 + m = j + (m + 1) by omega]

theorem tail_closure_antitone {X : Type*} [TopologicalSpace X] (g : X → X) (x : X) :
    Antitone fun m => closure (orbit g (g^[m] x)) :=
  antitone_nat_of_succ_le fun m => closure_mono (orbit_iterate_succ_subset g x m)

theorem tail_closure_stabilizes {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    (g : X → X) (x : X) :
    ∃ m : ℕ, ∀ m' ≥ m, closure (orbit g (g^[m'] x)) = closure (orbit g (g^[m] x)) := by
  let F : ℕ → Closeds X := fun m => ⟨closure (orbit g (g^[m] x)), isClosed_closure⟩
  obtain ⟨_, ⟨m, rfl⟩, hmin⟩ :=
    (wellFounded_lt (α := Closeds X)).has_min (Set.range F) ⟨F 0, 0, rfl⟩
  refine ⟨m, fun m' hm' => ?_⟩
  have hle : F m' ≤ F m := by
    show closure (orbit g (g^[m'] x)) ⊆ closure (orbit g (g^[m] x))
    exact tail_closure_antitone g x hm'
  have heq : F m' = F m := by
    by_contra hne
    exact hmin (F m') ⟨m', rfl⟩ (lt_of_le_of_ne hle hne)
  exact congrArg (fun s : Closeds X => (s : Set X)) heq

/-! ## Irreducible components of a closed set -/

theorem irred_subset_of_sUnion {X : Type*} [TopologicalSpace X] {S : Set (Set X)}
    (hfin : S.Finite) (hcl : ∀ s ∈ S, IsClosed s) {T : Set X} (hT : IsIrreducible T)
    (hsub : T ⊆ ⋃₀ S) : ∃ s ∈ S, T ⊆ s := by
  lift S to Finset (Set X) using hfin
  exact isIrreducible_iff_sUnion_isClosed.1 hT S (fun z hz => hcl z hz) hsub

theorem componentsIn_subset_cover {X : Type*} [TopologicalSpace X] {S : Set (Set X)}
    (hfin : S.Finite) (hcl : ∀ s ∈ S, IsClosed s) (hirr : ∀ s ∈ S, IsIrreducible s) :
    componentsIn (⋃₀ S) ⊆ S := by
  intro C hC
  obtain ⟨s, hsS, hCs⟩ := irred_subset_of_sUnion hfin hcl hC.1.1 hC.1.2
  have hsC : s ⊆ C := hC.2 ⟨hirr s hsS, Set.subset_sUnion_of_mem hsS⟩ hCs
  rwa [Set.Subset.antisymm hCs hsC]

theorem subset_sUnion_componentsIn {X : Type*} [TopologicalSpace X] {S : Set (Set X)}
    (hfin : S.Finite) (hcl : ∀ s ∈ S, IsClosed s) (hirr : ∀ s ∈ S, IsIrreducible s) :
    ⋃₀ S ⊆ ⋃₀ componentsIn (⋃₀ S) := by
  rintro w ⟨s0, hs0, hws0⟩
  obtain ⟨s, hs0s, hsmax⟩ := hfin.exists_le_maximal hs0
  have hsS : s ∈ S := hsmax.1
  refine ⟨s, ⟨⟨hirr s hsS, Set.subset_sUnion_of_mem hsS⟩, ?_⟩, hs0s hws0⟩
  rintro T ⟨hTirr, hTW⟩ hsT
  obtain ⟨s', hs'S, hTs'⟩ := irred_subset_of_sUnion hfin hcl hTirr hTW
  exact hTs'.trans (hsmax.2 hs'S (hsT.trans hTs'))

/-- A self-map of a finite set that is onto it is a bijection of it. -/
theorem bijOn_of_finite_of_forall_exists {α : Type*} {s : Set α} {f : α → α}
    (hs : s.Finite) (h : ∀ b ∈ s, ∃ a ∈ s, f a = b) : Set.BijOn f s s := by
  have := hs.to_subtype
  choose ψ hψs hψ using h
  let ψ' : s → s := fun b => ⟨ψ b.1 b.2, hψs b.1 b.2⟩
  have hinj : Function.Injective ψ' := by
    intro b1 b2 hb
    have hval := congrArg (fun a : s => f a.1) hb
    simp only [ψ', hψ] at hval
    exact Subtype.ext hval
  have hsurj : Function.Surjective ψ' := Finite.injective_iff_surjective.1 hinj
  refine ⟨?_, ?_, fun b hb => ⟨ψ b hb, hψs b hb, hψ b hb⟩⟩
  · intro a ha
    obtain ⟨b, hb⟩ := hsurj ⟨a, ha⟩
    have e : ψ b.1 b.2 = a := congrArg Subtype.val hb
    rw [← e, hψ]
    exact b.2
  · intro a1 ha1 a2 ha2 heq
    obtain ⟨b1, hb1⟩ := hsurj ⟨a1, ha1⟩
    obtain ⟨b2, hb2⟩ := hsurj ⟨a2, ha2⟩
    have e1 : ψ b1.1 b1.2 = a1 := congrArg Subtype.val hb1
    have e2 : ψ b2.1 b2.2 = a2 := congrArg Subtype.val hb2
    have hb12 : b1 = b2 := by
      apply Subtype.ext
      rw [← hψ b1.1 b1.2, ← hψ b2.1 b2.2, e1, e2, heq]
    subst hb12
    exact e1.symm.trans e2

theorem bijOn_image_componentsIn {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    {g : X → X} (hg : Continuous g) (hgc : IsClosedMap g) {W : Set X} (hW : IsClosed W)
    (hgW : g '' W = W) : Set.BijOn (fun C => g '' C) (componentsIn W) (componentsIn W) := by
  obtain ⟨S, hfin, hcl, hirr, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hW
  have hsub := componentsIn_subset_cover hfin hcl hirr
  have hcfin : (componentsIn (⋃₀ S)).Finite := hfin.subset hsub
  have hcov := subset_sUnion_componentsIn hfin hcl hirr
  refine bijOn_of_finite_of_forall_exists hcfin ?_
  intro C' hC'
  have hcover : C' ⊆ ⋃₀ ((fun C => g '' C) '' componentsIn (⋃₀ S)) := by
    intro y hy
    have hyW : y ∈ g '' ⋃₀ S := by rw [hgW]; exact hC'.1.2 hy
    obtain ⟨w, hw, rfl⟩ := hyW
    obtain ⟨C, hC, hwC⟩ := hcov hw
    exact ⟨g '' C, ⟨C, hC, rfl⟩, w, hwC, rfl⟩
  obtain ⟨_, ⟨C, hC, rfl⟩, hC'C⟩ := irred_subset_of_sUnion (hcfin.image _)
    (by rintro _ ⟨C, hC, rfl⟩; exact hgc _ (hcl C (hsub hC))) hC'.1.1 hcover
  refine ⟨C, hC, ?_⟩
  have hgCW : g '' C ⊆ ⋃₀ S := by rw [← hgW]; exact Set.image_mono hC.1.2
  have hirrC : IsIrreducible (g '' C) := hC.1.1.image g hg.continuousOn
  exact Set.Subset.antisymm (hC'.2 ⟨hirrC, hgCW⟩ hC'C) hC'C

theorem lemma_2_2_tail_closures_proof {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] (g : X → X) (hg : Continuous g) (hgc : IsClosedMap g)
    (x : X) :
    ∃ m : ℕ, (∀ m' ≥ m, closure (orbit g (g^[m'] x)) = closure (orbit g (g^[m] x))) ∧
      g '' closure (orbit g (g^[m] x)) = closure (orbit g (g^[m] x)) ∧
      Set.BijOn (fun C => g '' C) (componentsIn (closure (orbit g (g^[m] x))))
        (componentsIn (closure (orbit g (g^[m] x)))) := by
  obtain ⟨m, hm⟩ := tail_closure_stabilizes g x
  have himg : g '' closure (orbit g (g^[m] x)) = closure (orbit g (g^[m] x)) := by
    rw [← hgc.closure_image_eq_of_continuous hg, image_orbit_tail, hm (m + 1) (by omega)]
  exact ⟨m, hm, himg, bijOn_image_componentsIn hg hgc isClosed_closure himg⟩

end DMLPoly
