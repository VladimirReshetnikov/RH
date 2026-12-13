import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesPower

/-! Include the prefactor W. The row index d contributes its d-th
coefficient, while the column records the two words for degree k-d. -/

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

def prefactor (W k d : PTm n) := select (eqb (monus d k) zero) scalarZero (entry W d)
ipra_subst prefactor

def mixData (M x W N R i k : PTm n) :=
  pairT (pairT M x) (pairT (pairT W N) (pairT R (pairT i k)))
ipra_subst mixData

def mixPiece (M x W N R i k d t : PTm n) :=
  multiply (prefactor W k d) (inst2 (rectangleBody (pathChoiceMatrix xiRows)) t
    (pairT (pw M i) (pairRouteData M x N R i (monus k d))))
ipra_subst mixPiece

def mixMatrix : PTm 3 :=
  let x := fstT (var 2)
  let z := fstT (sndT (var 2))
  let y := sndT (sndT (var 2))
  mixPiece (fstT x) (sndT x) (fstT z) (sndT z) (fstT y) (fstT (sndT y)) (sndT (sndT y))
    (var 0) (var 1)

theorem mix_matrix_at (M x W N R i k d t : PTm n) :
    Γ ⊢[PRAAx] inst3 mixMatrix d t (mixData M x W N R i k) ≐ mixPiece M x W N R i k d t := by
  ipra_eval [mixMatrix,mixData,subst_mixPiece]

theorem mix_row (M x W N R i k d : PTm n) :
    Γ ⊢[PRAAx] RationalFiniteFubini.row mixMatrix d (pw R i * pw M i) (mixData M x W N R i k) ≐
      multiply (prefactor W k d) (expandedPower xiRows M x N R i (monus k d)) := by
  refine Prf.eqTrans ?_ (sum_homogeneous _ _ _ _)
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  ipra_enter [_ht] using [subst_pairT,subst_mixData,subst_prefactor,subst_pairRouteData]
  rw [← row_body_at]
  exact (row_entry _ _ _ _).eqTrans
    ((mix_matrix_at _ _ _ _ _ _ _ _ _).eqTrans (scaled_term _ _ _ _).eqSymm)

#print axioms mix_matrix_at
#print axioms mix_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
