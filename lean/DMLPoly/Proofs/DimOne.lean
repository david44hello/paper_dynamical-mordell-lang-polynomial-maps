-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DMLPoly.Defs
public import DMLPoly.Proofs.Orbit
public import DMLPoly.Proofs.Assembly
public import DMLPoly.Proofs.Exceptional

/-! # Theorem A in dimension one

In dimension one every infinite subset of every orbit is Zariski dense (`sec1_dim_one_proof`), so
the form of Theorem A for algebraically independent coefficients holds, and the reductions give
Theorem A and its "In particular".
-/

@[expose] public section

namespace DMLPoly

theorem thmA_dim_one_proof (d : ℕ) (hd : 2 ≤ d) : ThmA 1 d ∧ ThmADML 1 d := by
  have hA : ThmA 1 d :=
    thmA_of_alg_indep_proof 1 d le_rfl hd fun c _ x => sec1_dim_one_proof (tupleOfCoeffs c) x
  exact ⟨hA, thmA_DML_of_thmA_proof 1 d hA⟩

end DMLPoly
