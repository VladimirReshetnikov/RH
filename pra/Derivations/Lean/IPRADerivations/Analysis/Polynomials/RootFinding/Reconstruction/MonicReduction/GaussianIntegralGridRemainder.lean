import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianMonicReductionIntegral
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianReconstructionRoots
import IPRADerivations.Analysis.RationalArithmetic.Grids.GaussianRationalFiniteGridIdentity
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics

/-! # Integer remainders on a Gaussian grid

Reduce the monomial X^j modulo the monic polynomial with roots 0 through U.
The resulting U+1 coefficients are Gaussian integers, and the remainder takes
the value i^j at every grid point i, with no bound on j. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.GaussianIntegralGridRemainder

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (horner subst_horner horner_zero horner_succ hornerF evaluate
  qmul_canonical horner_canonical)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left qone_canonical qzero_add)
open GaussianReciprocalHorner (qadd_zero_right)
open GaussianRationalPowerMinusOne (monomial_length coefficient_at subst_monomial)
open GaussianRationalReciprocal (power subst_power power_zero power_succ)
open GaussianRationalIntegralRows (integral integralRows integral_congr integral_zero integral_one
  integral_mul integral_sub integral_rows_intro integral_rows_congr integral_of_gaussian
  subst_integral subst_integralRows)
open GaussianRationalLinearProduct (delayed subst_delayed delayed_zero delayed_succ linear
  subst_linear linear_length linear_lookup)
open GaussianRationalIntegralPolynomialBuffers (padded_integral singleton_integral monomial_integral)
open GaussianRationalReconstruction (reconstruct subst_reconstruct reconstruct_zero reconstruct_succ
  reconstruct_monic reconstruct_length)
open GaussianRationalFiniteGridIdentity (grid grid_lookup subst_grid gridPoint)
open GaussianRationalMonicReduction (reducedRemainder reduction_evaluation remainder_length
  subst_remainder evaluate_congr)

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

theorem delayed_integral (A i : PTm n) (h : Γ ⊢[PRAAx] integralRows A) :
    Γ ⊢[PRAAx] integral (delayed A (length A) i) := by
  ipra_cases (zero_or_succ i) as [hz,hs] with [h]
  · ipra_rw [hz] using [subst_integral,subst_delayed]
    exact integral_congr (delayed_zero _ _).eqSymm integral_zero
  · ipra_rw [hs] using [subst_integral,subst_delayed]
    exact integral_congr (delayed_succ _ _ _).eqSymm (padded_integral _ _ _ (.eqRefl _) h)

theorem linear_integral (A z : PTm n) (h : Γ ⊢[PRAAx] integralRows A)
    (hz : Γ ⊢[PRAAx] integral z) :
    Γ ⊢[PRAAx] integralRows (linear A z (length A)) := by
  apply integral_rows_intro
  ipra_enter [hi] with [h,hz] using
    [subst_integralRows,subst_integral,subst_entry,subst_length,subst_linear]
  have e := Order.le_of_lt_succ (lt_congr (.eqRefl _) (linear_length _ _ _) hi)
  exact integral_congr (linear_lookup _ _ _ _ e).eqSymm
    (integral_sub (padded_integral _ _ _ (.eqRefl _) h) (integral_mul (delayed_integral _ _ h) hz))

theorem grid_polynomial_integral (U k : PTm n) :
    Γ ⊢[PRAAx] integralRows (reconstruct (grid U) (succ U) k) := by
  ipra_induct k using [subst_integralRows,subst_reconstruct,subst_grid]
  · exact integral_rows_congr (reconstruct_zero _ _).eqSymm (singleton_integral _ integral_one)
  · ipra_step [ih] using [subst_integralRows,subst_reconstruct,subst_grid]
    ipra_scope i sh Δ
    refine integral_rows_congr (reconstruct_succ _ _ _).eqSymm (linear_integral _ _ ih ?_)
    refine integral_congr (grid_lookup _ _ ?_).eqSymm (integral_of_gaussian _)
    exact Order.lt_succ_of_le (le_congr (succ_monus_succ (sh U) i).eqSymm (.eqRefl _)
      (Common.monus_le_self (sh U) i))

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

#print axioms monomial_prefix
#print axioms monomial_evaluation
#print axioms delayed_integral
#print axioms linear_integral
#print axioms grid_polynomial_integral
#print axioms reduced_length
#print axioms reduced_integral
#print axioms reduced_evaluation

end LeanProofs.IPRA.Analysis.GaussianIntegralGridRemainder
