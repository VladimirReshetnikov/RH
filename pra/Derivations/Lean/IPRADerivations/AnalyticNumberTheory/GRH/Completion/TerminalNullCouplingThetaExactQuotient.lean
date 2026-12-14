import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectVector
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingVectorQuotient

/-! Recover a normalized coefficient vector by scaling its exact coordinate quotients.
No invertibility assumption on the divisor modulo q is needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries.Coefficients (coeffScale)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem exact_quotient (q F m A : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (norm : Γ ⊢[PRAAx] coeffScale q F one A ≐ A)
    (divisible : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift F) ⟶
      dvd (Syn.shift m) (entry (Syn.shift A) (var 0)))) :
    Γ ⊢[PRAAx] coeffScale q F m (quotientVector m F A) ≐ A := by
  refine Prf.eqTrans ?_ norm
  change Γ ⊢[PRAAx] scalarVector q F m (quotientVector m F A) ≐ scalarVector q F one A
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hm] using [subst_scalarVector,subst_quotientVector]
  have factor := eq_of_dvd' (Common.pos_of_one_le hm) (divisible.allOpen.wk.impE hl)
  refine (scalar_vector_at _ _ _ _ _ hl).eqTrans (Prf.eqTrans ?_ (project_at _ _ _ _ hl).eqSymm)
  exact congrAp2 remF ((congrMul (.eqRefl _) (quotient_vector_at _ _ _ _ hl)).eqTrans
    factor.eqSymm) (.eqRefl _)

#print axioms exact_quotient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
