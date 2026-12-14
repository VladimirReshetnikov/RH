import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingDenseSeries

/-! Evaluation reads the packed coefficient vectors as a sum of ordinary powers in the Kronecker index. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open HeckeColengthResidueSums (weighted_vector_at)

def pairedEvalBody : PTm 2 :=
  let v := fstT (var 1)
  pw (fstT v) (var 0) * inst2 pairedCoordBody (sndT v) (pairT (var 0) (sndT (var 1)))

def pairedEvalData (p F S H M d N b m s t r k z l : PTm n) :=
  pairT (pairT z l) (pairedParams p F S H M d N b m s t r k)
ipra_subst pairedEvalData

theorem paired_eval_term (p F S H M d N b m s t r k z l j : PTm n) :
    Γ ⊢[PRAAx] inst2 pairedEvalBody j (pairedEvalData p F S H M d N b m s t r k z l) ≐
      pw z j * pairedCoefficient p F S H M d N b m s t r k j l := by
  ipra_eval [pairedEvalBody,pairedEvalData,pairedParams,subst_inst2,subst_pairedCoefficient]

theorem paired_eval_at (p F S H M d N b m s t r k z l : PTm n)
    (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (eval (pw p (succ H)) F (pairedSeries p F S H M d N b m s t r k) z) l ≐
      rem (ap2 (sumF pairedEvalBody) (pw (succ d) N)
        (pairedEvalData p F S H M d N b m s t r k z l)) (pw p (succ H)) := by
  refine (weighted_vector_at _ _ _ _ _ _ _ hl).eqTrans (congrAp2 remF ?_ (.eqRefl _))
  ipra_rw [paired_count]
  apply sum_congr_bounded
  ipra_enter [hj] with [hl] using [subst_pairedSeries,subst_pairedEvalData]
  refine (coordinate_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (paired_eval_term _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqSymm)
  exact congrMul (congrAp2 powF (paired_exponent _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj) (.eqRefl _))
    (paired_coordinate _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj hl)

#print axioms paired_eval_term
#print axioms paired_eval_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
