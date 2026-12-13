import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesSeriesMatrix

/-! Flatten the full normal series in iPRA. The output is a single
rational sum with a fixed decoding of the index into an exponential
order, a prefactor degree, a degree path and a choice word. -/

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
open TerminalJetExponential (residue subst_residue subst_scalar summand series)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def seriesWidth (N M R H : PTm n) := succ N * mixWidth (succ M) R H
ipra_subst seriesWidth

theorem series_width (N M R H i : PTm n) (hr : Γ ⊢[PRAAx] le one R)
    (hi : Γ ⊢[PRAAx] lt i H) :
    Γ ⊢[PRAAx] le (succ N * mixWidth M R i) (seriesWidth N M R H) :=
  mul_le_mul_left _ (Common.mul_le_mul (pw_le_pw_exp hr (le_of_lt hi))
    (le_trans (pw_le_pw _ (le_succ_self M)) (pw_le_pw_exp (Common.one_le_succ _) (le_of_lt hi))))

theorem series_scale (p D I W A N k r i : PTm n) :
    Γ ⊢[PRAAx] summand p D I W A N k r i ≐ multiply (seriesScale p D I r i)
      (RationalPolynomialProductGaussianEmbedding.coefficient W (power A N i) (i*N) (succ N) k) := by
  ipra_cases (eq_or_ne (residue p D I i) r) as [ok,bad]
  · exact (select_one _ _ _ (eqb_of_eq ok)).eqTrans
      (multiply_congr (select_one _ _ _ (eqb_of_eq ok)).eqSymm (.eqRefl _))
  exact (select_zero _ _ _ (eqb_of_ne bad)).eqTrans
    ((multiply_congr (select_zero _ _ _ (eqb_of_ne bad)) (.eqRefl _)).eqTrans (multiply_zero_left _)).eqSymm

theorem series_summand_row (p D I W N A J B m R k r H i : PTm n)
    (hr : Γ ⊢[PRAAx] le (succ (H*N)) R) (hk : Γ ⊢[PRAAx] lt k R) (hi : Γ ⊢[PRAAx] lt i H) :
    let M := xiChoices p N J m
    let x := xiRowsData p N A J B m
    Γ ⊢[PRAAx] summand p D I W (xiTable p N A J B m) N k r i ≐
      RationalFiniteFubini.row seriesMatrix i (seriesWidth N M R H) (seriesData p D I M x W N R k r) := by
  intro M x
  have cap : Γ ⊢[PRAAx] le (succ (i*N)) R :=
    le_trans ((succ_monus_succ _ _).eqTrans (mul_le_mul_right _ (le_of_lt hi))) hr
  refine (series_scale _ _ _ _ _ _ _ _ _).eqTrans
    ((multiply_congr (.eqRefl _) (mix_coefficient _ _ _ _ _ _ _ _ _ _ cap hk)).eqTrans ?_)
  exact (series_row _ _ _ _ _ _ _ _ _ _ _ _
    (series_width _ _ _ _ _ (le_trans (Common.one_le_succ _) hk) hi)).eqSymm

def expandedSeries (p D I W N A J B m R k r H : PTm n) :=
  let M := xiChoices p N J m
  let x := xiRowsData p N A J B m
  rectangle seriesMatrix H (seriesWidth N M R H) (seriesData p D I M x W N R k r)
ipra_subst expandedSeries

theorem expand_series (p D I W N A J B m R k r H : PTm n)
    (hr : Γ ⊢[PRAAx] le (succ (H*N)) R) (hk : Γ ⊢[PRAAx] lt k R) :
    Γ ⊢[PRAAx] series p D I W (xiTable p N A J B m) N k r H ≐
      expandedSeries p D I W N A J B m R k r H := by
  refine Prf.eqTrans ?_ (rectangle_sum _ _ _ _).eqSymm
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  ipra_enter [hi] with [hr,hk] using [TerminalJetExponential.subst_args,subst_xiTable,subst_pairT,
    subst_seriesWidth,subst_xiChoices,subst_seriesData,subst_xiRowsData]
  exact (TerminalJetExponential.body_at _ _ _ _ _ _ _ _ _).eqTrans
    ((series_summand_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr hk hi).eqTrans (row_sum_at _ _ _ _).eqSymm)

#print axioms series_width
#print axioms series_scale
#print axioms series_summand_row
#print axioms expand_series

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
