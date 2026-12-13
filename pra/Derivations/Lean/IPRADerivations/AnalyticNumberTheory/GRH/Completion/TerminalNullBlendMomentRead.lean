import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentRemainder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentLocal

/-! A one-variable grid moment of any degree reads a coefficient of the integral remainder. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianLagrangeInterpolation (cellBody cell_body_at original_coefficient)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open MinorLift (gate subst_gate kernel)
open GaussianRationalFiniteGridIdentity (gridPoint)
open GaussianRationalReciprocal (power)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open MinorMoment (localSum local_at subst_localData)
open GaussianTranslatedNonconstant (recode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reducedData (U j k : PTm n) := GaussianLagrangeInterpolation.data (reducedPower U j) U k
ipra_subst reducedData [GaussianLagrangeInterpolation.subst_data]

theorem reduced_cell (W l U j i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ U)) :
    Γ ⊢[PRAAx] inst2 (multiplyBody cellBody) i (pairT (gate W l) (reducedData U j (quo l W))) ≐
      qmul (kernel W l U i) (power (gridPoint i) j) := by
  refine (multiply_body_at _ _ _ _).eqTrans ?_
  refine (qmul_congr (.eqRefl _) ((cell_body_at _ _ _ _).eqTrans
    ((qmul_congr (reduced_evaluation U j i hi) (.eqRefl _)).eqTrans (qmul_commutative _ _)))).eqTrans ?_
  exact (qmul_associative _ _ _).eqSymm

theorem local_remainder (W l U j : PTm n) (hl : Γ ⊢[PRAAx] le (quo l W) U) :
    Γ ⊢[PRAAx] localSum W l U j ≐
      qmul (gate W l) (recode (entry (reducedPower U j) (monus U (quo l W)))) := by
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _) (original_coefficient _ _ _
    (reduced_length U j) hl).eqSymm)
  refine Prf.eqTrans ?_ (sum_multiply _ _ _ _)
  change Γ ⊢[PRAAx] localSum W l U j ≐ GaussianRationalFiniteSum.sum (multiplyBody cellBody)
    (succ U) (pairT (gate W l) (reducedData U j (quo l W)))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_localData,subst_pairT,subst_gate,subst_reducedData]
  exact (local_at _ _ _ _ _).eqTrans (reduced_cell _ _ _ _ _ hi).eqSymm

#print axioms reduced_cell
#print axioms local_remainder

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
