import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMonicEvalHom
import IPRADerivations.Algebra.FiniteSeries.CharacterTrace

/-! # Sum a packed polynomial over the Fourier points

The polynomial A can depend on the copy and the word, but must
be common to all m evaluations. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem monic_trace_row (q F R S Z m A h : PTm n) :
    Γ ⊢[PRAAx] monicEval q F R S (monicPower q F R S Z h) m A ≐
      inst2 (doubleFoldBody traceRow) h (doubleFoldData q F m (traceArgs q F R S Z A)) := by
  refine Prf.eqTrans ?_ (double_fold_at _ _ _ _ _ _).eqSymm
  refine fold_congr monicEvalTerm traceRow _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_crossData,subst_monicPower,subst_traceArgs]
  exact (monic_eval_term _ _ _ _ _ _ _).eqTrans (trace_row_at _ _ _ _ _ _ _ _).eqSymm

theorem monic_trace (f : PTm 2) (q F R S Z m A x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le one m) (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z m)
    (ev : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 f (var 0) (Syn.shift x) ≐
        inst2 monicEvalBody (Syn.shift A) (monicEvalData (Syn.shift q) (Syn.shift F)
          (Syn.shift R) (Syn.shift S)
          (monicPower (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift Z) (var 0))
          (Syn.shift m)))) :
    Γ ⊢[PRAAx] residueVectorSumFold f q F m x ≐
      scalarVector q F (entry A zero * m) (unit (monicPacket q F R S)) := by
  refine Prf.eqTrans ?_ (character_trace q F R S Z A m hq hF hR hm hz)
  refine fold_congr f (doubleFoldBody traceRow) _ _ _ _ _ ?_
  ipra_enter [hh] using [subst_doubleFoldData,subst_traceArgs]
  refine (ev.allOpen.wk.impE hh).eqTrans ((monic_eval_at _ _ _ _ _ _ _).eqTrans ?_)
  exact monic_trace_row _ _ _ _ _ _ _ _

#print axioms monic_trace_row
#print axioms monic_trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
