import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesCoefficient

/-! Use a common width for all exponential indices. An entry is zero
outside its own convolution rectangle or at the wrong root residue. -/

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

def seriesScale (p D I r i : PTm n) :=
  select (eqb (residue p D I i) r) scalarZero (TerminalJetExponential.scalar p D I i)
ipra_subst seriesScale

def seriesData (p D I M x W N R k r : PTm n) :=
  pairT (pairT p (pairT D I)) (mixData M x W N R r k)
ipra_subst seriesData

def seriesCell (p D I M x W N R k r i t : PTm n) :=
  let w := mixWidth M R i
  let y := pairT w (mixData M x W N R i k)
  keepPath t (succ N*w) (multiply (seriesScale p D I r i) (inst2 (rectangleBody mixMatrix) t y))
ipra_subst seriesCell

def seriesMatrix : PTm 3 :=
  let a := fstT (var 2)
  let z := sndT (var 2)
  let b := fstT z
  let c := fstT (sndT z)
  let d := sndT (sndT z)
  seriesCell (fstT a) (fstT (sndT a)) (sndT (sndT a)) (fstT b) (sndT b)
    (fstT c) (sndT c) (fstT d) (sndT (sndT d)) (fstT (sndT d)) (var 0) (var 1)

theorem series_cell_at (p D I M x W N R k r i t : PTm n) :
    Γ ⊢[PRAAx] inst3 seriesMatrix i t (seriesData p D I M x W N R k r) ≐
      seriesCell p D I M x W N R k r i t := by
  ipra_eval [seriesMatrix,seriesData,mixData,subst_seriesCell]

theorem series_row (p D I M x W N R k r i T : PTm n)
    (ht : Γ ⊢[PRAAx] le (succ N * mixWidth M R i) T) :
    Γ ⊢[PRAAx] RationalFiniteFubini.row seriesMatrix i T (seriesData p D I M x W N R k r) ≐
      multiply (seriesScale p D I r i) (mixSum M x W N R i k) := by
  refine Prf.eqTrans ?_ (sum_homogeneous _ _ _ _)
  refine Prf.eqTrans ?_ (padded_body_sum _ _ _ _ ht)
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  ipra_enter [_ht] using [subst_pairT,subst_seriesData,subst_seriesScale,subst_mixData,subst_mixWidth]
  rw [← row_body_at]
  refine (row_entry _ _ _ _).eqTrans ((series_cell_at _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (padded_body_at _ _ _ _).eqSymm))
  unfold seriesCell
  ipra_rw [scaled_term] using [subst_keepPath]

#print axioms series_cell_at
#print axioms series_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
