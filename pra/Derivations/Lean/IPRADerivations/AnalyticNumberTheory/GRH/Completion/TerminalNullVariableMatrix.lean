import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableExpansion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRealCanonical
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionDivided

/-! Project the homogeneous substitution rows to a rational matrix independent of the input filling. -/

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

def matrixCell (Y G C m Q N d e j : PTm n) :=
  let b := succ d
  let H := pw b (volume Q N m)
  let R := homogeneousRow (linearMatrix Y G C m Q N) m (slotCount Q N) b H e d
  fstT (exponentCoefficient R (d*H) j)
ipra_subst matrixCell [subst_volume,subst_homogeneousRow,subst_linearMatrix,subst_slotCount,
  subst_exponentCoefficient]

def matrix (Y G C m Q N d : PTm 1) : PTm 3 :=
  let x := var 2
  matrixCell (inst1 Y x) (inst1 G x) (inst1 C x) (inst1 m x)
    (inst1 Q x) (inst1 N x) (inst1 d x) (var 0) (var 1)

theorem matrix_at (Y G C m Q N d : PTm 1) (e j x : PTm n) :
    inst3 (matrix Y G C m Q N d) e j x =
      matrixCell (inst1 Y x) (inst1 G x) (inst1 C x) (inst1 m x)
        (inst1 Q x) (inst1 N x) (inst1 d x) e j := by
  simp only [matrix,inst3,subst_matrixCell,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

def gridData (Y G C m Q N F r d : PTm n) :=
  let b := succ d
  linearImageData (linearMatrix Y G C m Q N) m (slotCount Q N) b (pw b (volume Q N m))
    d (fillingPolynomial F b r) (fillingHorizon F b r)
ipra_subst gridData [subst_linearImageData,subst_linearMatrix,subst_slotCount,subst_volume,
  subst_fillingPolynomial,subst_fillingHorizon]

theorem real_cell (Y G C m Q N F r d e j : PTm n) :
    Γ ⊢[PRAAx] fstT (inst3 linearGrid e j (gridData Y G C m Q N F r d)) ≐
      multiply (fstT (coefficient F r d e)) (matrixCell Y G C m Q N d e j) := by
  have h := RationalGaussianEmbedding.canonical_axis_roundtrip _ (filling_coefficient_canonical
    (Γ := Γ) F (succ d) r e) (realInteger_coefficient _ _ _ _).andE₂
  refine (congrFst (linear_grid_at _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
  refine (congrFst (GaussianRationalPowerAlgebra.qmul_commutative _ _)).eqTrans ?_
  exact (congrFst (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) h.eqSymm)).eqTrans
    ((real_product _ _).eqTrans (RationalAlgebra.multiply_commutative _ _))

#print axioms matrix_at
#print axioms real_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
