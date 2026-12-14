import IPRADerivations.Algebra.FiniteSeries.Folds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCorrectionSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightedFold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactors

/-! Evaluating the correction on the powers of E gives exactly the
inclusive prefix of the residual exponential coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)
open TerminalJetExponential (scales)
open HeckeColengthResidueSums (scalarVector weightedVector)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold)

variable {Γ : List (Fm PTm 1)}

def powerTable (q F R S E : PTm 1) : PTm 2 :=
  monicPower (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift E) (var 0)

theorem correction_prefix (p k F R S X U C E H : PTm 1) (hq : Γ ⊢[PRAAx] le one (pw p k)) :
    let q := pw p k
    Γ ⊢[PRAAx] correctionSum p k F R S X U C H (powerTable q F R S E) ≐
      residueVectorSumFold residualBody q F (succ H) (residualData p k F R S X U C E) := by
  intro q
  refine weighted_fold _ _ _ _ _ _ _ hq ?_
  rw [source_index]
  ipra_enter [hi] with [hq] using [subst_residualData,pw]
  refine .eqTrans ?_ (residual_at _ _ _ _ _ _ _ _ _ _).eqSymm
  simp only [q,powerTable,integralError,residualTerm,errorPiece,Syn.shift,pw,subst_ap2]
  exact one_product _ _ _ _ _ _ hq

theorem absorb_prefix (p k F R S X U D I C E d H : PTm 1)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] scales p D I C)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (root : Γ ⊢[PRAAx] monicPower (pw p k) F R S X D ≐ scalarVector (pw p k) F p U)
    (h : Γ ⊢[PRAAx] le (H+H) d) :
    let q := pw p k
    Γ ⊢[PRAAx] weightedVector one (clearedError p k F R S X I d (powerTable q F R S E)) q F (succ H) (var 0) ≐
      scalarVector q F (pw p d) (inst2 (prefixBody residualBody) H
        (prefixData q F (residualData p k F R S X U C E))) := by
  intro q
  refine (absorb_sum p k F R S X U D I C d H _ hp hs hq hF hR root h).eqTrans ?_
  exact scalar_right_congr q F _ ((correction_prefix p k F R S X U C E H
    (le_trans Common.one_le_two hq)).eqTrans (prefix_at _ _ _ _ _).eqSymm)

#print axioms correction_prefix
#print axioms absorb_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
