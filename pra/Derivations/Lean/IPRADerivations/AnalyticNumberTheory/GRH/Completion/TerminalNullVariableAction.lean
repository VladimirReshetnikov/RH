import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableDirection

/-! Read the ordinary row against a functional as a sum over the coefficients of a direction polynomial. -/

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
open MinorSubst (volume directionRow subst_directionRow)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one)
open TerminalJetChain (second second_at)
open RationalArithmetic (subst_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowTerms (P L : PTm 1) (F : PTm 2) : PTm 2 :=
  multiply (fstT (exponentCoefficient (inst1 P (var 1)) (inst1 L (var 1)) (var 0))) F

theorem row_terms_at (P L : PTm 1) (F : PTm 2) (j x : PTm n) :
    inst2 (rowTerms P L F) j x =
      multiply (fstT (exponentCoefficient (inst1 P x) (inst1 L x) j)) (inst2 F j x) := by
  simp only [rowTerms,inst2,subst_multiply,subst_fstT,subst_exponentCoefficient,subst_inst1,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem matrix_row (Y G C m Q N d i : PTm 1) (F : PTm 2) (J x : PTm n)
    (degree : Γ ⊢[PRAAx] totalDegree
      (degreeCounts (succ (inst1 d x)) (inst1 i x) (inst1 (slotCount Q N) x))
      (inst1 (slotCount Q N) x) ≐ inst1 d x) :
    let L := d * pw (succ d) (volume Q N m)
    let P := directionRow Y G C m Q N (succ d) i
    Γ ⊢[PRAAx] RationalFiniteFubini.row (second F (matrix Y G C m Q N d)) (inst1 i x) J x ≐
      RationalFiniteSum.sum (rowTerms P L F) J x := by
  intro L P
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [_hj] with [degree] using [subst_pairT,subst_inst1,totalDegree,subst_degreeCounts]
  rw [← GaussianRationalFubini.row_body_at]
  refine (GaussianRationalFubini.row_entry _ _ _ _).eqTrans ?_
  rw [second_at,matrix_at,row_terms_at]
  simp only [P,L,inst1,subst_directionRow,PTm.subst_succ,PTm.subst_mul,pw,subst_ap2,
    subst_volume,subst_slotCount] at degree ⊢
  exact RationalAlgebra.multiply_congr (matrix_on_degree _ _ _ _ _ _ _ _ _ degree) (.eqRefl _)

#print axioms row_terms_at
#print axioms matrix_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
