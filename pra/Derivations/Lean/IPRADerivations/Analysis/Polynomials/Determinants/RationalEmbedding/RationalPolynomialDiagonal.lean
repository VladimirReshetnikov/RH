import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarDiagonalDeterminant
import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalConstantMatrix
import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialDot

/-! # Diagonal changes of polynomial coordinates

A diagonal table with X on the first t diagonal entries and one on
the remaining entries contributes precisely X^t to a determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.RationalPolynomialDiagonal

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt)
open LeanProofs.IPRA.Foundations.BoundedFormulas (sg_of_zero)
open GaussianPolynomialDeterminantTerms (cell one_mul_canonical)
open GaussianRationalFiberVandermonde (table table_lookup delta)
open GaussianRationalHorner (evaluate horner_canonical qmul)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalReciprocal (power)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qone_canonical)
open GaussianRationalValueEquality (value_equal_of_code)
open GaussianScalarDeterminant (evaluatedTable scalarCellsEqual scalarRowEqual scalar_det_congr
  evaluated_lookup determinant_evaluation_specialization)
open GaussianScalarDiagonalDeterminant (diagonal_lookup weight weight_upper weight_lower diagonal_det)
open RationalArithmetic (select select_one select_zero)
open RationalConstantMatrix (buffer buffer_evaluation)
open RationalGaussianEmbedding (scalarOne embed_one)
open RationalPolynomialBuffersGaussianEmbedding (zeros)
open RationalPolynomialDeterminantTermsGaussianEmbedding (embeddedTable table_cell embedded_shape)
open RationalPolynomialDot (value empty)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coordinate (X d t i j : PTm n) :=
  select (eqb i j) (zeros (succ d)) (select (Signum.sg (monus t i)) (buffer scalarOne d) X)

private def body : PTm 3 :=
  coordinate (fstT (var 2)) (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 0) (var 1)

def diagonal (X d t l : PTm n) := table body l l (pairT X (pairT d t))

ipra_subst coordinate
ipra_subst diagonal

theorem lookup (X d t l i j : PTm n) (hi : Γ ⊢[PRAAx] lt i l) (hj : Γ ⊢[PRAAx] lt j l) :
    Γ ⊢[PRAAx] cell (diagonal X d t l) i j ≐ coordinate X d t i j := by
  refine (table_lookup body l l (pairT X (pairT d t)) i j hi hj).eqTrans ?_
  ipra_eval [body]

theorem at_coordinate (X d t z i j : PTm n) :
    Γ ⊢[PRAAx] value (coordinate X d t i j) d z ≐ qmul (delta i j) (weight (value X d z) t i) := by
  unfold coordinate
  ipra_cases (eq_or_ne i j) as [e,ne]
  · refine (RationalPolynomialDot.congr (select_one _ _ _ (eqb_of_eq e))).eqTrans ?_
    ipra_cases (lt_or_le i t) as [hi,hi] with [e]
    · exact (RationalPolynomialDot.congr (select_one _ _ _ (sg_lt hi))).eqTrans
        ((qmul_congr (delta_equal _ _ e) (weight_upper _ _ _ hi)).eqTrans
          (one_mul_canonical _ (horner_canonical _ _ _))).eqSymm
    · exact (RationalPolynomialDot.congr (select_zero _ _ _ (sg_of_zero hi))).eqTrans
        ((buffer_evaluation _ _ _).eqTrans (embed_one.eqTrans
          ((qmul_congr (delta_equal _ _ e) (weight_lower _ _ _ hi)).eqTrans
            (one_mul_canonical _ qone_canonical)).eqSymm))
  · exact (RationalPolynomialDot.congr (select_zero _ _ _ (eqb_of_ne ne))).eqTrans
      ((empty _ _).eqTrans ((qmul_congr (delta_unequal _ _ ne) (.eqRefl _)).eqTrans
        (qmul_zero_left _)).eqSymm)

theorem evaluated_at (X d t l z i j : PTm n) (hi : Γ ⊢[PRAAx] lt i l) (hj : Γ ⊢[PRAAx] lt j l) :
    Γ ⊢[PRAAx] cell (evaluatedTable (embeddedTable (diagonal X d t l) l d) l z) i j ≐
      cell (GaussianScalarDiagonalDeterminant.diagonal (value X d z) t l) i j :=
  (evaluated_lookup _ _ _ _ _ hi hj).eqTrans
    ((evaluate_congr (table_cell _ _ _ _ _ hi hj) (.eqRefl _)).eqTrans
      ((RationalPolynomialDot.congr (lookup _ _ _ _ _ _ hi hj)).eqTrans
        ((at_coordinate _ _ _ _ _ _).eqTrans (diagonal_lookup _ _ _ _ _ hi hj).eqSymm)))

theorem evaluated (X d t l z : PTm n) : Γ ⊢[PRAAx]
    scalarCellsEqual (evaluatedTable (embeddedTable (diagonal X d t l) l d) l z)
      (GaussianScalarDiagonalDeterminant.diagonal (value X d z) t l) l := by
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi,hj]
  exact value_equal_of_code (evaluated_at _ _ _ _ _ _ _ hi hj)

theorem determinant_evaluation (X d t l z : PTm n) (ht : Γ ⊢[PRAAx] le t l) :
    Γ ⊢[PRAAx] evaluate (GaussianPolynomialDeterminant.determinant (embeddedTable (diagonal X d t l) l d) l d) z ≐
      power (value X d z) t :=
  (determinant_evaluation_specialization _ _ _ _ (embedded_shape _ _ _)).eqTrans
    ((scalar_det_congr _ _ _ (evaluated X d t l z)).eqTrans (diagonal_det _ _ _ ht))

theorem first_column (X d l z : PTm n) (hl : Γ ⊢[PRAAx] le one l) :
    Γ ⊢[PRAAx] evaluate (GaussianPolynomialDeterminant.determinant (embeddedTable (diagonal X d one l) l d) l d) z ≐
      value X d z :=
  (determinant_evaluation _ _ _ _ _ hl).eqTrans
    (GaussianRationalPowerAlgebra.power_one _ (horner_canonical _ _ _))

#print axioms determinant_evaluation
#print axioms first_column

end LeanProofs.IPRA.Analysis.RationalPolynomialDiagonal
