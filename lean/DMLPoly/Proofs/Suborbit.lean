-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DMLPoly.Defs

/-!
# Density of every arithmetic suborbit

A polynomial relation on one progression yields a product relation on a tail
of the entire orbit. One factor must vanish identically, giving the original
relation on another tail. This works for an arbitrary polynomial self-map.
-/

public section

namespace DMLPoly

open MvPolynomial

variable {n : ℕ}

private theorem vanish_tail (i : Fin n) (g : (Fin n → ℂ) → (Fin n → ℂ)) (x : Fin n → ℂ)
    (h : ZariskiDense (orbit g x)) (a : ℕ) (p : MvPolynomial (Fin n) ℂ)
    (hp : ∀ j ≥ a, eval (g^[j] x) p = 0) : p = 0 := by
  induction a generalizing p with
  | zero =>
    apply h
    rintro _ ⟨j,rfl⟩
    exact hp j (Nat.zero_le _)
  | succ a ih =>
    let q := X i - C (g^[a] x i)
    have hq : q ≠ 0 := by
      intro he
      have hc := congrArg (eval (fun _ ↦ g^[a] x i + 1)) he
      simp [q] at hc
    refine (mul_eq_zero.mp (ih (q*p) ?_)).resolve_left hq
    intro j hj
    rw [map_mul]
    rcases hj.eq_or_lt with rfl|hlt
    · simp [q]
    rw [hp _ hlt, mul_zero]

private theorem pullback (f : Fin n → MvPolynomial (Fin n) ℂ) (p : MvPolynomial (Fin n) ℂ)
    (i : ℕ) : ∃ q : MvPolynomial (Fin n) ℂ, ∀ y, eval y q = eval ((polyMap f)^[i] y) p := by
  induction i with
  | zero => exact ⟨p, fun _ ↦ rfl⟩
  | succ i ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨eval₂ C f q, fun y ↦ ?_⟩
    rw [← eval_assoc, Function.iterate_succ_apply]
    exact hq (polyMap f y)

/-- A dense orbit of a polynomial self-map stays dense on every positive-step progression. -/
theorem sec5_4_dense_progressions_proof {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℂ)
    (x : Fin n → ℂ) (h : ZariskiDense (orbit (polyMap f) x))
    (a b : ℕ) (hb : 0 < b) :
    ZariskiDense (Set.range fun k : ℕ => (polyMap f)^[a + b * k] x) := by
  intro p hp
  cases n with
  | zero =>
    apply h
    intro y _
    rw [Subsingleton.elim y ((polyMap f)^[a+b*0] x)]
    exact hp _ ⟨0,rfl⟩
  | succ n =>
    choose q hq using pullback f p
    have hz : ∏ i ∈ Finset.range b, q (i+1) = 0 := by
      apply vanish_tail 0 (polyMap f) x h a
      intro j hj
      rw [map_prod]
      let t := (j-a) % b
      let k := (j-a) / b
      have ht : t < b := Nat.mod_lt _ hb
      have hd : t + b * k = j-a := Nat.mod_add_div _ _
      refine Finset.prod_eq_zero (Finset.mem_range.mpr (show b - t - 1 < b by omega)) ?_
      rw [hq, ← Function.iterate_add_apply]
      apply hp
      refine ⟨k+1, ?_⟩
      dsimp only
      rw [Nat.mul_succ, show a + (b*k+b) = b-t-1+1+j by omega]
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
    apply vanish_tail 0 (polyMap f) x h (i+1)
    intro j hj
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Function.iterate_add_apply, ← hq, hi, map_zero]

end DMLPoly
