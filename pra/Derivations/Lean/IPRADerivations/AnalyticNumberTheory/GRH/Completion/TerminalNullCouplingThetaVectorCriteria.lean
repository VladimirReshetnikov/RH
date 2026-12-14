import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectVector
import IPRADerivations.DiophantineNumberTheory.LinearCongruenceCriteria

/-! # Divisibility characterizes scalar equations on reduced vectors

Any witness gives the gcd divisibility test on every initial segment.
For a reduced target, passing the test on the full vector suffices
to recover a witness by the coordinatewise solver. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.LinearCongruence
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem vector_necessary (q D c B Z I : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hc : Γ ⊢[PRAAx] le one c)
    (hi : Γ ⊢[PRAAx] le I D) (eq : Γ ⊢[PRAAx] scalarVector q D c Z ≐ B) :
    Γ ⊢[PRAAx] vectorDivisible q I c B := by
  unfold vectorDivisible
  ipra_enter [hl] with [hq,hc,hi,eq] using [subst_scalarVector]
  ipra_scope l sh Δ
  have read := (entry_congr eq.eqSymm (.eqRefl l)).eqTrans
    (scalar_vector_at _ _ _ _ _ (lt_of_lt_of_le hl hi))
  have pos := Common.pos_of_one_le hq
  exact congruence_necessary (Common.pos_of_one_le hc) pos (rem_eq_of_eq_rem pos read).eqSymm

theorem vector_sufficient (q D c B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hc : Γ ⊢[PRAAx] le one c)
    (red : Γ ⊢[PRAAx] scalarVector q D one B ≐ B)
    (div : Γ ⊢[PRAAx] vectorDivisible q D c B) :
    Γ ⊢[PRAAx] scalarVector q D c (solveVector q D c B) ≐ B := by
  refine Prf.eqTrans ?_ red
  refine packed_vectors_eq_of_entries D _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hi] with [hq,hc,div] using [subst_scalarVector,subst_solveVector,subst_vectorDivisible]
  refine (scalar_vector_at _ _ _ _ _ hi).eqTrans ?_
  exact (solve_vector_entry _ _ _ _ _ hq hc hi div).eqTrans (project_at _ _ _ _ hi).eqSymm

#print axioms vector_necessary
#print axioms vector_sufficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
