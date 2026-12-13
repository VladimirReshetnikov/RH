import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearSlotGrid

/-! Every output coefficient of the computed polynomial is the
contraction of the original coefficient list with one matrix column. -/

set_option autoImplicit false
set_option maxHeartbeats 1480000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (qadd qzero evaluate subst_evaluate)
open GaussianRationalPolynomialBuffers (zeros added zeros_length added_length zeros_evaluation
  added_evaluation subst_zeros subst_added)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalSyntheticDivision (qone subst_qone qone_canonical)
open GaussianRationalMonicReduction (subst_singleton singleton_length singleton_evaluation evaluate_congr)
open TerminalFillingKronecker (totalDegree)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open GaussianRationalPolynomialProduct (product subst_product product_length product_evaluation)
open GaussianRationalPolynomialPowers (power_length power_evaluation)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient)
open GaussianRationalCoefficientScaling (scaled scaled_length evaluation_linearity subst_scaled)
open GaussianRationalSyntheticDivision (qmul_zero_left qmul_zero_right qadd_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalLowCoefficientConvolution (exponent_inside exponent_outside)
open GaussianRationalSyntheticDivision (qzero_canonical qzero_add)
open GaussianRationalPolynomialBuffers (zeros_lookup added_lookup)
open GaussianRationalCoefficientScaling (scaled_lookup)
open GaussianRationalFubini (column subst_column column_entry columnBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem linear_image_prefix_coefficient (M m N b H d P K L j : PTm n) :
    Γ ⊢[PRAAx] exponentCoefficient (linearImagePrefix M m N b H d P K L) (d*H) j ≐
      column linearGrid j L (linearImageData M m N b H d P K) := by
  ipra_induct_upto L using [subst_exponentCoefficient,subst_linearImagePrefix,subst_column,
    subst_linearImageData]
  · ipra_rw [linear_image_zero M m N b H d P K] using [subst_exponentCoefficient]
    exact (linear_zero_coefficient _ _).eqTrans (GaussianRationalFiniteSum.sum_zero _ _).eqSymm
  · ipra_step [ih,_hi] using [subst_exponentCoefficient,subst_linearImagePrefix,subst_column,
      subst_linearImageData]
    exact (linear_image_next _ _ _ _ _ _ _ _ _ _).eqTrans
      ((qadd_congr ih (.eqRefl _)).eqTrans (GaussianRationalFiniteSum.sum_succ _ _ _).eqSymm)

theorem linear_image_coefficient (M m N b H d P K j : PTm n) :
    Γ ⊢[PRAAx] exponentCoefficient (linearImage M m N b H d P K) (d*H) j ≐
      column linearGrid j (succ K) (linearImageData M m N b H d P K) :=
  linear_image_prefix_coefficient _ _ _ _ _ _ _ _ _ _

#print axioms linear_image_prefix_coefficient
#print axioms linear_image_coefficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
