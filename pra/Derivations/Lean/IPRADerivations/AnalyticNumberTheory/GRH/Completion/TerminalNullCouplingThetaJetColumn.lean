import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetTotal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCorrectionSum

/-! Identify a degree of the computed correction with the integral vector used in the divisibility argument. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalJetExponential (scales)
open HeckeColengthResidueSums (scalarVector weightedVector)

variable {Γ : List (Fm PTm 1)}

/-- Supply the coefficient in degree l of each power of the error to the
integral correction program. The power index is the innermost variable. -/
def residualColumn (p k F R S N E l : PTm 1) : PTm 2 :=
  entry (jetPower (Syn.shift (pw p k)) (Syn.shift F) (Syn.shift R) (Syn.shift S)
    (Syn.shift N) (Syn.shift E) (var 0)) (Syn.shift l)

theorem correction_at_degree (p k F R S X U C N E H l : PTm 1)
    (hq : Γ ⊢[PRAAx] le one (pw p k)) (hl : Γ ⊢[PRAAx] lt l N) :
    Γ ⊢[PRAAx] correctionSum p k F R S X U C H (residualColumn p k F R S N E l) ≐
      entry (jetCorrection p k F R S X U C N E H) l := by
  refine Prf.eqTrans ?_ (jet_sum_at jetResidualBody (pw p k) F N (succ H)
    (jetResidualData p k F R S X U C N E) l hl).eqSymm
  refine weighted_fold _ _ _ _ _ _ _ hq ?_
  rw [source_index]
  ipra_enter [_hi] with [hq,hl] using [subst_jetResidualData,pw]
  refine Prf.eqTrans ?_ (jet_slice_at _ _ _ _).eqSymm
  refine Prf.eqTrans ?_ (entry_congr
    (jet_residual_at _ _ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqSymm
  refine Prf.eqTrans ?_ (jet_error_piece_at _ _ _ _ _ _ _ _ _ _ _ _ hl).eqSymm
  simp only [residualColumn,integralError,errorPiece,Syn.shift,pw,subst_ap2]
  exact one_product _ _ _ _ _ _ hq

theorem absorb_at_degree (p k F R S X U D I C N E d H l : PTm 1)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] scales p D I C)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (root : Γ ⊢[PRAAx] monicPower (pw p k) F R S X D ≐ scalarVector (pw p k) F p U)
    (h : Γ ⊢[PRAAx] le (H+H) d) (hl : Γ ⊢[PRAAx] lt l N) :
    let q := pw p k
    let A := residualColumn p k F R S N E l
    Γ ⊢[PRAAx] weightedVector one (clearedError p k F R S X I d A) q F (succ H) (var 0) ≐
      scalarVector q F (pw p d) (entry (jetCorrection p k F R S X U C N E H) l) := by
  intro q A
  refine (absorb_sum p k F R S X U D I C d H A hp hs hq hF hR root h).eqTrans ?_
  exact scalar_right_congr q F _ (correction_at_degree p k F R S X U C N E H l
    (le_trans Common.one_le_two hq) hl)

#print axioms correction_at_degree
#print axioms absorb_at_degree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
