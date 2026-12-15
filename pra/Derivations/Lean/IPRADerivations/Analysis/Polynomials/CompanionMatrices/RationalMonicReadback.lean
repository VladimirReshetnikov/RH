import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnComposition
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIntegralMatrixIteration
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicAction

/-! The first column of the monic action gives the coefficient list
in reverse order. Canonical rational output codes let us transport
integrality back to the actual finite remainder. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.Analysis.RationalMonicReadback

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianMonicCompanionAction (multiplication_matrix_cell)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (values_congr values_lookup row_shape_at)
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_complement stage_zero normalized_values_entry)
open GaussianRationalSyntheticCoefficientValues (singleton_evaluation)
open GaussianTranslatedNonconstant (recode_congr recode_eq)
open RationalArithmetic (guard_congr select_one select_zero)
open RationalDeterminantPrimeIntegral (integral integralMatrix subst_integralMatrix)
open RationalGaussianEmbedding (embed embed_canonical scalarZero)
open RationalMatrixProductDeterminant (product product_cell)
open RationalMonicSplitProduct (productRemainder)
open RationalNormalForm (wellFormed normalize_well_formed)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open RationalPolynomialMonicHornerReductionGaussianEmbedding (remainder_coefficient_well_formed)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup)
open RationalMonicAction (action power)
open RationalIntegralMatrixIteration (at_cell)
open RationalSquareComposition (lift)
open RationalColumnComposition (first at_first)
open RationalIntegralBuffers (transfer)
open RationalMonicIteration (iterate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem first_cell (F G m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (action F G m) (slot m i) zero ≐ embed (cell G i zero) := by
  let A := matrix F m one
  let B := matrix G m one
  let x := embed (scalarZero : PTm n)
  have hm := le_trans (Common.one_le_succ i) hi
  have h := multiplication_matrix_cell A B m zero zero x (slot m i) zero (slot_range m i hi) hm
  have len := row_shape_at _ _ _ i (RationalBivariateGaussianEmbedding.embedded_row_shape G m zero) hi
  have e := entry_congr (values_congr (stage_zero A B m zero zero) (.eqRefl m) (.eqRefl x))
    (slot_complement m i hi)
  exact h.eqTrans (e.eqTrans ((normalized_values_entry B m i x hi).eqTrans
    ((values_lookup _ _ _ _ hi).eqTrans ((singleton_evaluation _ _ len).eqSymm.eqTrans
      ((recode_congr (matrix_lookup G m one i zero hi (le_refl one))).eqTrans
        (recode_eq _ (embed_canonical _)))))))

private theorem diagonal (x i j : PTm n) (hx : Γ ⊢[PRAAx] wellFormed x) :
    Γ ⊢[PRAAx] wellFormed (RationalScalarDiagonal.entry x i j) := by
  ipra_by_cases e : i ≐ j with *
  · exact guard_congr (select_one _ _ _ (eqb_of_eq e)) hx
  · exact guard_congr (select_zero _ _ _ (eqb_of_ne e)) (normalize_well_formed _ _ (le_refl one))

theorem canonical (F G m x k i : PTm n) (hx : Γ ⊢[PRAAx] wellFormed x)
    (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx] wellFormed (cell (iterate F G m x k) i zero) := by
  ipra_cases (zero_or_succ k) as [hz,hs] with [hx,hi]
  · ipra_rw [hz,RationalMonicIteration.start F G m x]
    exact guard_congr (RationalMonicConstant.lookup _ _ _ hi) (diagonal _ _ _ hx)
  · ipra_rw [hs,RationalMonicIteration.advance F G m x (pred k)]
    exact remainder_coefficient_well_formed _ _ _ _ _ _ _ _ hi (zero_le _)

private theorem read (p F G m x k B W i : PTm n) (hx : Γ ⊢[PRAAx] wellFormed x)
    (h : Γ ⊢[PRAAx] first (power F G m x k) (lift (product B W m) m) m)
    (int : Γ ⊢[PRAAx] integralMatrix p (product B W m) m)
    (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx] integral p (cell (iterate F G m x k) i zero) := by
  have hs := slot_range m i hi
  have hm := le_trans (Common.one_le_succ i) hi
  have e := (first_cell F (iterate F G m x k) m i hi).eqSymm.eqTrans
    ((at_first h hs).eqTrans (matrix_lookup _ _ _ _ _ hs hm))
  have canonicalProduct := guard_congr (product_cell B W m _ zero hs hm)
    (RationalFiniteSum.sum_well_formed _ _ _)
  exact transfer _ (canonical_equal_of_embedding _ _ (canonical F G m x k i hx hi) canonicalProduct e)
    (at_cell _ _ _ _ _ int hs hm)

theorem rows (p F G m x k B W : PTm n) (hx : Γ ⊢[PRAAx] wellFormed x)
    (h : Γ ⊢[PRAAx] first (power F G m x k) (lift (product B W m) m) m)
    (int : Γ ⊢[PRAAx] integralMatrix p (product B W m) m) :
    Γ ⊢[PRAAx] RationalIntegralCompanion.rows p (iterate F G m x k) m := by
  unfold RationalIntegralCompanion.rows
  ipra_enter [hi] with [hx,h,int] using [subst_integralMatrix]
  exact read _ _ _ _ _ _ _ _ _ hx h int hi

#print axioms rows

end LeanProofs.IPRA.Analysis.RationalMonicReadback
