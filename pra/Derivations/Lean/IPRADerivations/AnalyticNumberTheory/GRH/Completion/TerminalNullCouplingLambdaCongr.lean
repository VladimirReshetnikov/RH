import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingLambdaProduct

/-! The product uses only the first L entries of its two index lists. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (product_fold_congr_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem lambda_congr (q F R S Λ A B A' B' L : PTm n)
    (ha : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      entry (Syn.shift A) (var 0) ≐ entry (Syn.shift A') (var 0)))
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      entry (Syn.shift B) (var 0) ≐ entry (Syn.shift B') (var 0))) :
    Γ ⊢[PRAAx] lambdaProduct q F R S Λ A B L ≐ lambdaProduct q F R S Λ A' B' L := by
  apply product_fold_congr_bounded lambdaBody lambdaBody
  ipra_enter [hi] using [subst_pairT]
  refine (lambda_body_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (lambda_body_at _ _ _ _).eqSymm)
  exact entry_congr (entry_congr (.eqRefl _) (ha.allOpen.wk.impE hi)) (hb.allOpen.wk.impE hi)

#print axioms lambda_congr

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
