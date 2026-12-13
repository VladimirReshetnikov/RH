import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesRectangle
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesRows

/-! Expand a power of the actual coupling polynomial into a single rational
sum indexed by a pair of words, one recording cumulative degrees and
one choosing a coupling and an internal convolution path at each step. -/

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

open RationalPolynomialPowers (power)
open RationalPolynomialBuffersGaussianEmbedding (padded subst_padded padded_inside)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def expandedPower (f : PTm 3) (M x N R i k : PTm n) :=
  rectangle (pathChoiceMatrix f) (pw R i) (pw M i) (pairRouteData M x N R i k)
ipra_subst expandedPower

theorem expand_path (f : PTm 3) (M x A N R i k : PTm n) (h : Γ ⊢[PRAAx] rowCoefficients f M x A N)
    (hk : Γ ⊢[PRAAx] lt k R) :
    Γ ⊢[PRAAx] pathSum A N R i k ≐ expandedPower f M x N R i k := by
  refine Prf.eqTrans ?_ (rectangle_sum _ _ _ _).eqSymm
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  ipra_enter [hw] with [h,hk] using [subst_pairT,subst_pathData,subst_pairRouteData,subst_rowCoefficients]
  exact (path_body_at _ _ _ _ _ _).eqTrans
    ((path_choice_row _ _ _ _ _ _ _ _ _ h hw hk).eqTrans (row_sum_at _ _ _ _).eqSymm)

theorem expand_xi_power (p N A J B m i k : PTm n) (hk : Γ ⊢[PRAAx] lt k (succ (i*N))) :
    Γ ⊢[PRAAx] entry (power (xiTable p N A J B m) N i) k ≐
      expandedPower xiRows (xiChoices p N J m) (xiRowsData p N A J B m) N (succ (i*N)) i k :=
  (path_power _ _ _ _ _ (le_refl _) hk).eqTrans
    (expand_path _ _ _ _ _ _ _ _ (xi_rows_sum _ _ _ _ _ _) hk)

theorem expand_xi_padded (p N A J B m R i k : PTm n)
    (hr : Γ ⊢[PRAAx] le (succ (i*N)) R) (hk : Γ ⊢[PRAAx] lt k R) :
    Γ ⊢[PRAAx] RationalPolynomialBuffersGaussianEmbedding.padded
      (power (xiTable p N A J B m) N i) (succ (i*N)) k ≐
      expandedPower xiRows (xiChoices p N J m) (xiRowsData p N A J B m) N R i k :=
  (padded_path_power _ _ _ _ _ hr).eqTrans
    (expand_path _ _ _ _ _ _ _ _ (xi_rows_sum _ _ _ _ _ _) hk)

#print axioms expand_path
#print axioms expand_xi_power
#print axioms expand_xi_padded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
