import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableMatrix

/-! Taking the real part commutes with column readout because the filling coefficients are real. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem projected_cell (Y G C m Q N S V r : PTm 1) (e j x : PTm n) :
    let d := traceHeightSum V r r
    let D := gridData Y G C m Q N (slotFilling N S V r) r d
    Γ ⊢[PRAAx] inst2 (realBody (columnBody linearGrid)) e (pairT j (inst1 D x)) ≐
      inst2 (columnBody (first (slotScalar N S V r) (matrix Y G C m Q N d))) e (pairT j x) := by
  intro d D
  have h : inst2 (realBody (columnBody linearGrid)) e (pairT j (inst1 D x)) =
      fstT (inst2 (columnBody linearGrid) e (pairT j (inst1 D x))) := by
    simp only [inst2,realBody,subst_fstT]
  rw [h]
  refine (congrFst (column_entry _ _ _ _)).eqTrans (Prf.eqTrans ?_ (column_entry _ _ _ _).eqSymm)
  rw [first_at,slot_scalar_at,matrix_at]
  simp only [D,d,inst1,subst_gridData]
  exact real_cell _ _ _ _ _ _ _ _ _ _ _

theorem projected_column (Y G C m Q N S V r : PTm 1) (j L x : PTm n) :
    let d := traceHeightSum V r r
    let D := gridData Y G C m Q N (slotFilling N S V r) r d
    Γ ⊢[PRAAx] fstT (GaussianRationalFubini.column linearGrid j L (inst1 D x)) ≐
      RationalFiniteFubini.column (first (slotScalar N S V r) (matrix Y G C m Q N d)) j L x := by
  intro d D
  refine (real_sum (columnBody linearGrid) L (pairT j (inst1 D x))).eqTrans ?_
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_pairT,subst_inst1]
  simp only [← GaussianRationalFubini.column_body_at]
  exact projected_cell Y G C m Q N S V r _ _ _

#print axioms projected_cell
#print axioms projected_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
