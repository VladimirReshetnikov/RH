import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableProjection

/-! The ordinary column reads the real part of the image polynomial coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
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

variable {Γ : List (Fm PTm 1)}

theorem matrix_column (Y G C m Q N S V r j : PTm 1) :
    let d := traceHeightSum V r r
    let H := pw (succ d) (volume Q N m)
    Γ ⊢[PRAAx] RationalFiniteFubini.column
      (first (slotScalar N S V r) (matrix Y G C m Q N d)) j (slotTerms N S V r) (var 0) ≐
      fstT (exponentCoefficient (slotImage Y G C m Q N S V r) (d*H) j) := by
  intro d H
  have h := projected_column (Γ := Γ) Y G C m Q N S V r j (slotTerms N S V r) (var 0)
  simp only [slot_inst] at h
  exact h.eqSymm.eqTrans (congrFst (slot_image_coefficient Y G C m Q N S V r j)).eqSymm

#print axioms matrix_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
