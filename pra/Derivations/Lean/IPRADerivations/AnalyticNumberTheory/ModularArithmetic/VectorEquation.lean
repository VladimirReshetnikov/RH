import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.VectorScaling
import IPRADerivations.DiophantineNumberTheory.LinearCongruenceVector

/-! # Solving a scalar equation on packed residue vectors

A witness supplies both solvability of every coordinate congruence and
the packed representation of the target vector. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.LinearCongruence
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem solve_vector (q D c B Z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hc : Γ ⊢[PRAAx] le one c)
    (eq : Γ ⊢[PRAAx] scalarVector q D c Z ≐ B) :
    Γ ⊢[PRAAx] scalarVector q D c (solveVector q D c B) ≐ B := by
  refine Prf.eqTrans ?_ eq
  refine packed_vectors_eq_of_entries D _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hq,hc,eq] using [subst_scalarVector,subst_solveVector]
  have reduced := scalar_solution_at hl eq
  refine (scalar_vector_at _ _ _ _ _ hl).eqTrans ?_
  ipra_rw [solve_vector_at _ _ _ _ _ hl] using [rem]
  exact (solve_of_witness _ _ _ _ hq hc reduced).eqTrans
    (reduced.eqSymm.eqTrans (scalar_vector_at _ _ _ _ _ hl).eqSymm)

#print axioms solve_vector

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
