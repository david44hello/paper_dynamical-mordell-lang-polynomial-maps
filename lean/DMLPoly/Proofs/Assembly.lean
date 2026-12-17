-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DMLPoly.Defs
public import Mathlib.Data.Set.Finite.Lattice

/-! # Assembly of return sets: §4.4 assembly, §5.4 final step, Theorem A ⇒ its "In particular" -/

@[expose] public section

namespace DMLPoly
open MvPolynomial

/-! ## Closure properties of `IsFiniteUnionAP` -/

/-- A finite set is a finite set together with finitely many progressions (here none). -/
theorem isFiniteUnionAP_of_finite {N : Set ℕ} (h : N.Finite) : IsFiniteUnionAP N :=
  ⟨h.toFinset, ∅, by simp, by simp⟩

/-- A single progression `a + bℕ`, `b > 0`. -/
theorem isFiniteUnionAP_range (a b : ℕ) (hb : 0 < b) :
    IsFiniteUnionAP (Set.range fun k : ℕ => a + b * k) :=
  ⟨∅, {(a, b)}, by simp [hb], by simp⟩

/-- `IsFiniteUnionAP` is closed under binary union. -/
theorem IsFiniteUnionAP.union {N M : Set ℕ} (hN : IsFiniteUnionAP N) (hM : IsFiniteUnionAP M) :
    IsFiniteUnionAP (N ∪ M) := by
  classical
  obtain ⟨F1, P1, hP1, rfl⟩ := hN
  obtain ⟨F2, P2, hP2, rfl⟩ := hM
  refine ⟨F1 ∪ F2, P1 ∪ P2, fun p hp => ?_, ?_⟩
  · rcases Finset.mem_union.1 hp with h | h
    exacts [hP1 p h, hP2 p h]
  · ext j
    simp only [Set.mem_union, Finset.coe_union, Set.mem_iUnion, Finset.mem_union, exists_prop,
      Finset.mem_coe, Set.mem_range]
    constructor
    · rintro ((h | ⟨p, hp, h⟩) | (h | ⟨p, hp, h⟩))
      exacts [Or.inl (Or.inl h), Or.inr ⟨p, Or.inl hp, h⟩, Or.inl (Or.inr h),
        Or.inr ⟨p, Or.inr hp, h⟩]
    · rintro ((h | h) | ⟨p, hp | hp, h⟩)
      exacts [Or.inl (Or.inl h), Or.inr (Or.inl h), Or.inl (Or.inr ⟨p, hp, h⟩),
        Or.inr (Or.inr ⟨p, hp, h⟩)]

/-- `IsFiniteUnionAP` is closed under finite indexed unions. -/
theorem isFiniteUnionAP_biUnion {α : Type*} (s : Finset α) (g : α → Set ℕ)
    (h : ∀ a ∈ s, IsFiniteUnionAP (g a)) : IsFiniteUnionAP (⋃ a ∈ s, g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isFiniteUnionAP_of_finite Set.finite_empty
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a (Finset.mem_insert_self a s)).union
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-! ## §4.4 assembly -/

/-- Split `ℕ` into the times before `j₀` and the `b` progressions `j₀ + r + bℕ`, `r < b`. -/
theorem eq_lt_union_residues (N : Set ℕ) (j₀ b : ℕ) (hb : 0 < b) :
    N = (N ∩ {j | j < j₀}) ∪
      ⋃ r ∈ Finset.range b, (N ∩ Set.range fun k : ℕ => j₀ + r + b * k) := by
  ext j
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
    Finset.mem_range, Set.mem_range, exists_prop]
  constructor
  · intro hj
    by_cases hlt : j < j₀
    · exact Or.inl ⟨hj, hlt⟩
    · refine Or.inr ⟨(j - j₀) % b, Nat.mod_lt _ hb, hj, (j - j₀) / b, ?_⟩
      rw [add_assoc, Nat.mod_add_div]
      omega
  · rintro (⟨hj, _⟩ | ⟨r, _, hj, _⟩) <;> exact hj

theorem sec4_4_assembly_proof (N : Set ℕ) (j₀ b : ℕ) (hb : 0 < b) (ι : ℕ → Type*)
    [∀ r, Finite (ι r)] (P : (r : ℕ) → ι r → ℕ → Prop)
    (hN : ∀ r < b, ∀ k, j₀ + r + b * k ∈ N ↔ ∀ i, P r i k)
    (hP : ∀ r < b, ∀ i, (∀ k, P r i k) ∨ {k | P r i k}.Finite) : IsFiniteUnionAP N := by
  rw [eq_lt_union_residues N j₀ b hb]
  refine (isFiniteUnionAP_of_finite ((Set.finite_lt_nat j₀).subset Set.inter_subset_right)).union
    (isFiniteUnionAP_biUnion _ _ fun r hr => ?_)
  rw [Finset.mem_range] at hr
  have key : (N ∩ Set.range fun k : ℕ => j₀ + r + b * k) =
      (fun k => j₀ + r + b * k) '' {k | ∀ i, P r i k} := by
    ext j
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hj, k, rfl⟩
      exact ⟨k, (hN r hr k).1 hj, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨(hN r hr k).2 hk, k, rfl⟩
  rw [key]
  by_cases hall : ∀ i k, P r i k
  · have huniv : {k | ∀ i, P r i k} = Set.univ := Set.eq_univ_of_forall fun k i => hall i k
    rw [huniv, Set.image_univ]
    exact isFiniteUnionAP_range (j₀ + r) b hb
  · simp only [not_forall] at hall
    obtain ⟨i, k, hk⟩ := hall
    have hfin : {k | P r i k}.Finite := (hP r hr i).resolve_left fun h => hk (h k)
    have hsub : {k | ∀ i, P r i k} ⊆ {k | P r i k} := fun k hk' => hk' i
    exact isFiniteUnionAP_of_finite ((hfin.subset hsub).image _)

/-! ## Eventually periodic orbits -/

/-- If `g^{i+p}(x) = g^i(x)` with `p > 0`, every return set of `x` is a finite set together with
finitely many progressions. -/
theorem returnSet_of_iterate_eq {X : Type*} (g : X → X) (x : X) (Z : Set X) (i p : ℕ)
    (hp : 0 < p) (heq : g^[i + p] x = g^[i] x) : IsFiniteUnionAP (returnSet g x Z) := by
  have hper : ∀ k, g^[i + p * k] x = g^[i] x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show i + p * (k + 1) = p + (i + p * k) by ring, Function.iterate_add_apply, ih,
        ← Function.iterate_add_apply, add_comm p i, heq]
  have hper' : ∀ r k, g^[i + r + p * k] x = g^[i + r] x := by
    intro r k
    rw [show i + r + p * k = r + (i + p * k) by ring, Function.iterate_add_apply, hper,
      ← Function.iterate_add_apply, add_comm r i]
  refine sec4_4_assembly_proof (returnSet g x Z) i p hp (fun _ => Unit)
    (fun r _ _ => g^[i + r] x ∈ Z) (fun r _ k => ?_) (fun r _ _ => ?_)
  · simp only [returnSet, Set.mem_ofPred_eq, hper']
    exact ⟨fun h _ => h, fun h => h ()⟩
  · by_cases hr : g^[i + r] x ∈ Z
    · exact Or.inl fun _ => hr
    · exact Or.inr (by simp [hr])

/-- Theorem A's "In particular" for one map: if every infinite subset of the orbit of `x` is
Zariski dense, the return set of `x` to every closed subvariety is a finite set together with
finitely many progressions. -/
theorem returnSet_zeroSet_isFiniteUnionAP {K : Type*} [CommRing K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) K) (x : Fin n → K)
    (hdense : InfiniteOrbitSubsetsDense f x) (S : Set (MvPolynomial (Fin n) K)) :
    IsFiniteUnionAP (returnSet (polyMap f) x (zeroSet S)) := by
  by_cases hinj : Function.Injective fun j : ℕ => (polyMap f)^[j] x
  · by_cases hfin : (returnSet (polyMap f) x (zeroSet S)).Finite
    · exact isFiniteUnionAP_of_finite hfin
    · have hA : ((fun j : ℕ => (polyMap f)^[j] x) '' returnSet (polyMap f) x (zeroSet S)).Infinite :=
        Set.Infinite.image hinj.injOn hfin
      have hsub : (fun j : ℕ => (polyMap f)^[j] x) '' returnSet (polyMap f) x (zeroSet S) ⊆
          orbit (polyMap f) x := Set.image_subset_range _ _
      have hS : ∀ q ∈ S, q = 0 := fun q hq => hdense _ hsub hA q (by
        rintro _ ⟨j, hj, rfl⟩
        exact hj q hq)
      have huniv : returnSet (polyMap f) x (zeroSet S) = Set.range fun k : ℕ => 0 + 1 * k := by
        ext j
        simp only [Set.mem_range, zero_add, one_mul, exists_eq, iff_true]
        intro q hq
        rw [hS q hq, map_zero]
      rw [huniv]
      exact isFiniteUnionAP_range 0 1 one_pos
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨a, b, hab, hne⟩ := hinj
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h
      exact returnSet_of_iterate_eq _ x _ a (p + 1) (Nat.succ_pos p)
        (by rw [← add_assoc]; exact hab.symm)
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h
      exact returnSet_of_iterate_eq _ x _ b (p + 1) (Nat.succ_pos p)
        (by rw [← add_assoc]; exact hab)

/-! ## Theorem A ⇒ its "In particular" -/

theorem thmA_DML_of_thmA_proof (n d : ℕ) (h : ThmA n d) : ThmADML n d := by
  obtain ⟨E, hE, hc⟩ := h
  exact ⟨E, hE, fun c hc' x S => returnSet_zeroSet_isFiniteUnionAP _ _ ((hc c hc').2 x) S⟩

/-! ## §5.4 final step -/

theorem sec5_4_final_step_proof {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ)
    (hB : ∀ S : Set (MvPolynomial (Fin n) ℂ),
      IsFiniteUnionAP (returnSet (polyMap f) x (zeroSet S)))
    (hsub : ∀ a b : ℕ, 0 < b → ZariskiDense (Set.range fun k : ℕ => (polyMap f)^[a + b * k] x)) :
    InfiniteOrbitSubsetsDense f x := by
  intro A hA hAinf p hp
  obtain ⟨F, P, hPpos, hN⟩ := hB {p}
  have hAimg : A ⊆ (fun j : ℕ => (polyMap f)^[j] x) '' returnSet (polyMap f) x (zeroSet {p}) := by
    intro y hy
    obtain ⟨j, rfl⟩ := hA hy
    refine ⟨j, fun q hq => ?_, rfl⟩
    rw [Set.mem_singleton_iff.1 hq]
    exact hp _ hy
  rcases P.eq_empty_or_nonempty with hPe | ⟨⟨a, b⟩, hab⟩
  · refine absurd (Set.Finite.subset (Set.Finite.image _ ?_) hAimg) hAinf
    rw [hN, hPe]
    simp
  · refine hsub a b (hPpos _ hab) p ?_
    rintro _ ⟨k, rfl⟩
    have hk : a + b * k ∈ returnSet (polyMap f) x (zeroSet {p}) := by
      rw [hN]
      exact Or.inr (Set.mem_iUnion₂.2 ⟨(a, b), hab, k, rfl⟩)
    exact hk p rfl

end DMLPoly
