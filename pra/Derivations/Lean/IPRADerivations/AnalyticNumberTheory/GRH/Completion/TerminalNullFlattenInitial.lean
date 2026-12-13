import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFlattenPrefix

/-! The empty word gives exactly the constant coefficient of the
zeroth power, including the degenerate radix one. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append subst_append digit_new digit_before)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (select subst_select select_zero select_one multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalPolynomialBuffersGaussianEmbedding (padded padded_inside padded_outside subst_padded)
open RationalPolynomialPowers (powerPrefix subst_powerPrefix prefix_zero prefix_succ power)
open RationalPolynomialProductGaussianEmbedding
  (contribution contribution_inside contribution_outside product_lookup product subst_product)
open RationalFiniteSum (subst_sum)
open TerminalJetChain (sum_of_zero)
open RationalPolynomialProductGaussianEmbedding (coefficient_zero coefficient_succ subst_coefficient)
open RationalGaussianRealPart (rational_sum_zero)
open TerminalJetExponential (add_zero_right)
open RationalFiniteSum (sum_well_formed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem empty_path (A N B w : PTm n) :
    Γ ⊢[PRAAx] pathValue A N B w zero zero ≐ scalarOne :=
  (select_one _ _ _ (eqb_of_eq (zero_le _))).eqTrans (select_one _ _ _ (eqb_of_eq (.eqRefl _)))

theorem empty_path_sum (A N B : PTm n) :
    Γ ⊢[PRAAx] pathSum A N B zero zero ≐ scalarOne := by
  refine (RationalSumSegments.sum_congr _ (pw_zero _) (.eqRefl _)).eqTrans
    ((RationalFiniteSum.sum_succ _ zero _).eqTrans ?_)
  refine (RationalAlgebra.add_congr (rational_sum_zero _ _)
    ((path_body_at _ _ _ _ _ _).eqTrans (empty_path _ _ _ _))).eqTrans ?_
  exact (RationalAlgebra.add_commutative _ _).eqTrans
    (add_zero_right _ (RationalNormalForm.normalize_well_formed _ _ (le_refl _)))

theorem path_initial (A N B K : PTm n) :
    Γ ⊢[PRAAx] pathAgrees (powerPrefix A N K zero) A N B zero := by
  unfold pathAgrees
  ipra_enter [hk] using [subst_powerPrefix,subst_pathSum]
  have eq := le_antisymm (le_congr (.eqRefl _) (zero_mul _) (Common.le_of_lt_succ hk)) (zero_le _)
  ipra_rw [eq,prefix_zero] using [subst_entry,subst_pathSum]
  exact (GaussianRationalMonicReduction.singleton_lookup _).eqTrans (empty_path_sum _ _ _).eqSymm

#print axioms empty_path
#print axioms empty_path_sum
#print axioms path_initial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
