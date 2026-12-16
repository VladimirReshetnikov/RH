import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSignedQuadratic
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnTransport

/-! # Signed combinations of columns of bounded squared length

Metric Cauchy–Schwarz bounds each entry of the Gram matrix, including
the off-diagonal entries. This does not require independence of the
columns or an inverse of their Gram matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalSyntheticBounds (natCode natCode_order)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalBlockMatrices (subMat_at)
open RationalOrthogonalBasis (colVec)
open RationalGramPrefix (metric_gram_block)
open RationalSignedEnergy (entryBound rowBound signedColumn signed_quadratic)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm rationalEq_multiply_congr)
open RationalArgmin (rationalEq rationalLE subst_rationalLE transitive reflexive)
open RationalPositiveDefiniteInverse (quadForm bilinearForm metric_cauchy_schwarz
  rationalLE_mul_nonneg rationalLE_of_rationalEq_left)
open RationalSquaredBounds (within scale_nonneg subst_within)
open SpreadRamifiedDifference (total)
open private add_one_eq_succ from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem gram_entry (G U L m i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rationalEq (cell (metricGram G U L m) i j)
      (bilinearForm G (colVec U L i) (colVec U L j) L) := by
  have block := metric_gram_block G U L m i j one one
    (le_congr (add_one_eq_succ i).eqSymm (.eqRefl _) hi)
    (le_congr (add_one_eq_succ j).eqSymm (.eqRefl _) hj)
  have pos : Γ ⊢[PRAAx] lt zero one := le_refl one
  have eq := (subMat_at (metricGram G U L m) i j one one zero zero pos pos).eqTrans
    (cell_congr (.eqRefl _) (add_zero _) (add_zero _))
  exact rationalEq_trans (rationalEq_of_eq eq.eqSymm) (matEq_at block pos pos)

theorem gram_bound (G U L m a : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G L) (piv : Γ ⊢[PRAAx] positivePivots G L)
    (cap : Γ ⊢[PRAAx] columnCap G U L m a) :
    Γ ⊢[PRAAx] entryBound (metricGram G U L m) m a := by
  unfold entryBound rowBound
  ipra_enter [hi,hj] with [sym,piv,cap] using
    [subst_metricGram,subst_symmetric,subst_positivePivots,subst_columnCap,subst_within,
      GaussianPolynomialDeterminantTerms.subst_cell]
  ipra_scope [i,j] sh Δ shifting [G,U,L,m]
  have eq := rationalEq_symm (gram_entry G' U' L' m' i j hi hj)
  have cs := metric_cauchy_schwarz G' (colVec U' L' i) (colVec U' L' j) L' sym piv
  exact rationalLE_of_rationalEq_left (rationalEq_multiply_congr eq eq)
    (transitive cs.andE₂.andE₂ (rationalLE_mul_nonneg cs.andE₁ cs.andE₂.andE₁
      (column_cap_at cap hi) (column_cap_at cap hj)))

theorem combination_cap (b : ZB) (G U V L m x a t : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G L) (piv : Γ ⊢[PRAAx] positivePivots G L)
    (ha : Γ ⊢[PRAAx] rationalLE scalarZero a)
    (cap : Γ ⊢[PRAAx] columnCap G U L m a)
    (signed : Γ ⊢[PRAAx] signedColumn b V m x)
    (mass : Γ ⊢[PRAAx] le (total b m x) t) :
    Γ ⊢[PRAAx] rationalLE (quadForm G (matMul U V L m one) L)
      (multiply (multiply a (natCode t)) (natCode t)) := by
  have pos : Γ ⊢[PRAAx] lt zero one := le_refl one
  have pull := matEq_at (gram_product G U V L m one) pos pos
  have est := signed_quadratic b _ V m x a ha (gram_bound G U L m a sym piv cap) signed
  have nn := natCode_order zero _ (zero_le (Γ := Γ) (total b m x))
  have leq := natCode_order _ _ mass
  exact rationalLE_of_rationalEq_left (rationalEq_symm pull)
    (transitive est (rationalLE_mul_nonneg (scale_nonneg ha _) nn
      (rationalLE_mul_nonneg ha nn (reflexive _) leq) leq))

#print axioms gram_bound
#print axioms combination_cap

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
