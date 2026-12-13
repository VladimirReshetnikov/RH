import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentReal
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianMonicReductionIntegral
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianReconstructionRoots

/-! Evaluate the integral monomial buffer used by monic division at an arbitrary Gaussian point. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem monomial_prefix (j z k : PTm n) (hk : Γ ⊢[PRAAx] le k j) :
    Γ ⊢[PRAAx] horner (GaussianRationalPowerMinusOne.monomial j) z (succ k) ≐ power z k := by
  ipra_induct_upto k using [subst_horner,subst_monomial,subst_power]
  · refine (horner_succ _ _ _).eqTrans (Prf.eqTrans ?_ (power_zero _).eqSymm)
    refine (qadd_congr ?_ ((coefficient_at j zero (zero_lt_succ _)).eqTrans
      (RationalArithmetic.select_zero _ _ _ Signum.sg_zero))).eqTrans (qzero_add _ qone_canonical)
    exact (qmul_congr (horner_zero _ _) (.eqRefl _)).eqTrans (qmul_zero_left _)
  · ipra_step [ih,hi] with [hk] using [subst_horner,subst_monomial,subst_power]
    refine (horner_succ _ _ _).eqTrans ?_
    refine (qadd_congr (qmul_congr ih (.eqRefl _)) ?_).eqTrans
      ((qadd_zero_right _ (qmul_canonical _ _)).eqTrans (power_succ _ _).eqSymm)
    exact (coefficient_at _ _ (Order.lt_succ_of_le (le_trans hi hk))).eqTrans
      (RationalArithmetic.select_one _ _ _ (Signum.sg_succ _))

theorem monomial_evaluation (j z : PTm n) :
    Γ ⊢[PRAAx] evaluate (GaussianRationalPowerMinusOne.monomial j) z ≐ power z j :=
  (congrAp3 hornerF (monomial_length j) (.eqRefl _) (.eqRefl _)).eqTrans
    (monomial_prefix j z j (le_refl _))

#print axioms monomial_prefix
#print axioms monomial_evaluation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
