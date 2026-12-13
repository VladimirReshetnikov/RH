import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesMix

/-! Flatten the convolution of the prefactor and the power of xi into
one sum. The zero cases of both convolution guards are included. -/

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
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalFiniteSum (subst_sum sum_well_formed)
open TerminalJetChain (sum_of_zero)
open GaussianRationalTupleExpansion (choiceBody choiceData choice_body_at subst_choiceData tupleData subst_tupleData)
open RationalScalarDeterminantGaussianEmbedding (product_zero product_succ)
open GaussianRationalFubini (row_body_at row_entry)
open RationalFiniteFubini (rowFirst row_sum_at)
open GaussianRationalFiniteProduct (offset_at)
open RationalSumSegments (sum_congr)
open RationalGaussianRealPart (rational_sum_zero)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (divide_unique)

open RationalPolynomialPowers (power subst_power)
open RationalPolynomialProductGaussianEmbedding
  (coefficient contribution contribution_inside contribution_outside subst_contribution
    contribution_body_at)
open GaussianRationalPolynomialProduct (subst_data)
open RationalSumLinearity (scaled_term sum_homogeneous scaledBody scaledSum)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem mix_contribution (p N A J B m W R i k d : PTm n)
    (hr : Γ ⊢[PRAAx] le (succ (i*N)) R) (hk : Γ ⊢[PRAAx] lt k R) :
    let M := xiChoices p N J m
    let x := xiRowsData p N A J B m
    Γ ⊢[PRAAx] contribution W (power (xiTable p N A J B m) N i) (i*N) k d ≐
      RationalFiniteFubini.row mixMatrix d (pw R i * pw M i) (mixData M x W N R i k) := by
  intro M x
  refine Prf.eqTrans ?_ (mix_row _ _ _ _ _ _ _ _).eqSymm
  ipra_cases (lt_or_le k d) as [high,low] with [hr,hk]
  · have e := select_zero _ scalarZero (entry W d)
      (eqb_of_ne (a := monus d k) (b := zero) (.impI (le_lt_absurd _ Prf.hyp0 high.wk)))
    exact (contribution_outside _ _ _ _ _ high).eqTrans
      ((multiply_congr e (.eqRefl _)).eqTrans (multiply_zero_left _)).eqSymm
  exact (contribution_inside _ _ _ _ _ low).eqTrans
    (multiply_congr (select_one _ _ _ (eqb_of_eq low)).eqSymm
      (expand_xi_padded _ _ _ _ _ _ _ _ _ hr (lt_of_le_of_lt (Common.monus_le_self _ _) hk)))

def mixWidth (M R i : PTm n) := pw R i * pw M i
ipra_subst mixWidth

def mixSum (M x W N R i k : PTm n) :=
  rectangle mixMatrix (succ N) (mixWidth M R i) (mixData M x W N R i k)
ipra_subst mixSum

theorem mix_coefficient (p N A J B m W R i k : PTm n)
    (hr : Γ ⊢[PRAAx] le (succ (i*N)) R) (hk : Γ ⊢[PRAAx] lt k R) :
    Γ ⊢[PRAAx] RationalPolynomialProductGaussianEmbedding.coefficient
      W (power (xiTable p N A J B m) N i) (i*N) (succ N) k ≐
      mixSum (xiChoices p N J m) (xiRowsData p N A J B m) W N R i k := by
  refine Prf.eqTrans ?_ (rectangle_sum _ _ _ _).eqSymm
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  ipra_enter [_hd] with [hr,hk] using [GaussianRationalPolynomialProduct.subst_data,subst_power,
    subst_xiTable,subst_pairT,subst_mixWidth,subst_mixData,subst_xiChoices,subst_xiRowsData]
  exact (contribution_body_at _ _ _ _ _).eqTrans
    ((mix_contribution _ _ _ _ _ _ _ _ _ _ _ hr hk).eqTrans (row_sum_at _ _ _ _).eqSymm)

#print axioms mix_contribution
#print axioms mix_coefficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
