import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearSlotImageValue

/-! Reading by exponent commutes with zero, addition and scaling,
including coefficients beyond the last stored exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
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

theorem linear_zero_coefficient (D j : PTm n) :
    Γ ⊢[PRAAx] exponentCoefficient (zeros (succ D)) D j ≐ qzero := by
  ipra_cases (lt_or_le D j) as [out,inside]
  · exact exponent_outside _ _ _ out
  · exact (exponent_inside _ _ _ inside).eqTrans
      (zeros_lookup _ _ (Order.lt_succ_of_le (Common.monus_le_self D j)))

theorem linear_add_coefficient (P Q D j : PTm n) :
    Γ ⊢[PRAAx] exponentCoefficient (added P Q (succ D)) D j ≐
      qadd (exponentCoefficient P D j) (exponentCoefficient Q D j) := by
  ipra_cases (lt_or_le D j) as [out,inside]
  · exact (exponent_outside _ _ _ out).eqTrans
      ((qadd_congr (exponent_outside _ _ _ out) (exponent_outside _ _ _ out)).eqTrans
        (qzero_add _ qzero_canonical)).eqSymm
  exact (exponent_inside _ _ _ inside).eqTrans
    ((added_lookup _ _ _ _ (Order.lt_succ_of_le (Common.monus_le_self D j))).eqTrans
      (qadd_congr (exponent_inside _ _ _ inside) (exponent_inside _ _ _ inside)).eqSymm)

theorem linear_scaled_coefficient (P c D j : PTm n) (len : Γ ⊢[PRAAx] length P ≐ succ D) :
    Γ ⊢[PRAAx] exponentCoefficient (scaled P c) D j ≐ qmul c (exponentCoefficient P D j) := by
  ipra_cases (lt_or_le D j) as [out,inside] with [len]
  · exact (exponent_outside _ _ _ out).eqTrans
      ((qmul_congr (.eqRefl _) (exponent_outside _ _ _ out)).eqTrans (qmul_zero_right c)).eqSymm
  have bound := lt_congr (.eqRefl _) len.eqSymm (Order.lt_succ_of_le (Common.monus_le_self D j))
  exact (exponent_inside _ _ _ inside).eqTrans ((scaled_lookup _ _ _ bound).eqTrans
    (qmul_congr (.eqRefl _) (exponent_inside _ _ _ inside).eqSymm))

#print axioms linear_zero_coefficient
#print axioms linear_add_coefficient
#print axioms linear_scaled_coefficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
