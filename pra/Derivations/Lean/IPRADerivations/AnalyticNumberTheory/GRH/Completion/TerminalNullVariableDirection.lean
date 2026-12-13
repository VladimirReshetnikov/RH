import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableMatrix

/-! Read a slot row of the prescribed degree without the padding used for zero coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue

open_ipra
open LeanProofs.IPRA.Analysis
open MinorSubst (linearMatrix subst_linearMatrix volume subst_volume homogeneousRow subst_homogeneousRow
  linearGrid linear_grid_at linearImageData subst_linearImageData slotImage slot_image_coefficient)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon subst_fillingPolynomial subst_fillingHorizon)
open TerminalFillingTraceLabelCounts (traceHeightSum subst_traceHeightSum)
open TerminalJetDivisibility (coefficient subst_coefficient)
open TerminalJetChain (first first_at sum_eq)
open RationalArithmetic (multiply)
open GaussianRationalFubini (columnBody column_entry)
open RationalGaussianRealPart (realBody real_sum real_product)
open MinorSubst (volume directionRow subst_directionRow)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem matrix_on_degree (Y G C m Q N d e j : PTm n)
    (degree : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) e (slotCount Q N)) (slotCount Q N) ≐ d) :
    let H := pw (succ d) (volume Q N m)
    Γ ⊢[PRAAx] matrixCell Y G C m Q N d e j ≐
      fstT (exponentCoefficient (directionRow Y G C m Q N (succ d) e) (d*H) j) := by
  intro H
  have h : Γ ⊢[PRAAx] homogeneousRow (linearMatrix Y G C m Q N) m (slotCount Q N)
      (succ d) H e d ≐ directionRow Y G C m Q N (succ d) e := sel_one (eqb_of_eq degree)
  apply congrFst
  ipra_congr (exponentCoefficient (var 0) (var 1) (var 2) : PTm 3)
    with [h, .eqRefl (d*H), .eqRefl j]

#print axioms matrix_on_degree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
