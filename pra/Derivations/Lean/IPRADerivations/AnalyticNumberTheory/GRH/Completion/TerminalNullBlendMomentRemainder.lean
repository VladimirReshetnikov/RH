import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentHorner
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentMonic

/-! Reduce arbitrary powers modulo the node polynomial without changing any grid value or losing integrality. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (horner subst_horner horner_zero horner_succ hornerF evaluate
  qmul_canonical horner_canonical)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left qone_canonical qzero_add)
open GaussianReciprocalHorner (qadd_zero_right)
open GaussianRationalPowerMinusOne (monomial_length coefficient_at subst_monomial)
open GaussianRationalReciprocal (power subst_power power_zero power_succ)
open GaussianRationalMonicReduction (reducedRemainder reduction_evaluation remainder_length)
open GaussianRationalFiniteGridIdentity (grid grid_lookup subst_grid gridPoint)
open GaussianRationalReconstruction (reconstruct subst_reconstruct reconstruct_monic reconstruct_length)
open GaussianRationalIntegralRows (integralRows integral_row_at)
open GaussianRationalIntegralPolynomialBuffers (monomial_integral)
open GaussianRationalMonicReduction (subst_remainder evaluate_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def nodePolynomial (U : PTm n) := reconstruct (grid U) (succ U) (succ U)
ipra_subst nodePolynomial [subst_reconstruct,subst_grid]

def reducedPower (U j : PTm n) :=
  reducedRemainder (nodePolynomial U) (GaussianRationalPowerMinusOne.monomial j) (succ U) j
ipra_subst reducedPower [reducedRemainder,subst_remainder,subst_monomial]

theorem reduced_length (U j : PTm n) :
    Γ ⊢[PRAAx] length (reducedPower U j) ≐ succ U := remainder_length _ _ _ _

theorem reduced_integral (U j : PTm n) :
    Γ ⊢[PRAAx] integralRows (reducedPower U j) :=
  (GaussianMonicReductionIntegral.integral_prefix _ _ _ (succ j) (Common.one_le_succ U)
    (reconstruct_length _ _ _) (grid_polynomial_integral U (succ U)) (monomial_integral j)
    (le_congr (.eqRefl _) (monomial_length j).eqSymm (le_refl _))).andE₂

theorem reduced_evaluation (U j i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ U)) :
    Γ ⊢[PRAAx] evaluate (reducedPower U j) (gridPoint i) ≐ power (gridPoint i) j := by
  have z := (evaluate_congr (.eqRefl (nodePolynomial U)) (grid_lookup U i hi).eqSymm).eqTrans
    (GaussianReconstructionRoots.listed_root_zero _ _ _ hi)
  refine Prf.eqTrans ?_ (monomial_evaluation j _)
  refine Prf.eqSymm ((reduction_evaluation (nodePolynomial U) _ _ _ _ (Common.one_le_succ U)
    (reconstruct_length _ _ _) (reconstruct_monic _ _ _) (monomial_length j)).eqTrans ?_)
  exact (qadd_congr ((qmul_congr z (.eqRefl _)).eqTrans (qmul_zero_left _)) (.eqRefl _)).eqTrans
    (qzero_add _ (horner_canonical _ _ _))

#print axioms reduced_length
#print axioms reduced_integral
#print axioms reduced_evaluation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
