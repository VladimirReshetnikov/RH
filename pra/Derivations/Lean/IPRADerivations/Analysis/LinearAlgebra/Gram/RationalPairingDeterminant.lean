import IPRADerivations.Analysis.LinearAlgebra.Gram.CrossGramCauchySchwarz
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingCells

/-! # Determinants of rectangular pairings for a positive rational metric -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7900

namespace LeanProofs.IPRA.Analysis.RationalMetricPairing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianRationalMetric (qnormSq)
open GaussianScalarDeterminant (scalarDet)
open RationalArgmin (rationalEq rationalLE rationalLE_congr)
open RationalArithmetic (multiply)
open RationalDivision (multiply_rationalEq_congr)
open RationalGaussianEmbedding (embed_eq_iff)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPositiveDefiniteInverse (pd_factor_matEq)
open RationalRowSpanGaussianEmbedding (matrix)
open RationalScalarDeterminantGaussianEmbedding (determinant embedded_determinant norm_determinant)
open RationalSymmetricFactorization (scaledFactor pivotWeight symmetric positivePivots)
open TerminalRowMinorGram (crossGram)
open TerminalRowGramHadamardReal (weighted_gram_real_nonnegative)
open TerminalRowGramPivotOrder (determinantValue)
open TerminalCrossGramCauchySchwarz (cross_gram_determinant_schwarz)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G b : PTm n}

def columns (G X b m : PTm n) := matrix (matMul (scaledFactor G b) X b b m) b m

ipra_subst columns [RationalRowSpanGaussianEmbedding.subst_matrix,subst_matMul,
  RationalSymmetricFactorization.subst_scaledFactor]

theorem pairing_square (X Y A m : PTm n)
    (sg : Γ ⊢[PRAAx] symmetric G b) (pg : Γ ⊢[PRAAx] positivePivots G b)
    (eq : Γ ⊢[PRAAx] matEq A (pairing G X Y b m) m m) :
    Γ ⊢[PRAAx] qnormSq (scalarDet (crossGram pivotWeight
      (columns G X b m) (columns G Y b m) b m (pairT G b)) m) ≐
        multiply (determinant A m) (determinant A m) := by
  have fac := pairing_factor G _ _ X Y b m (pd_factor_matEq G b sg pg)
  exact norm_determinant A _ m (pairing_cells _ _ _ _ _ _ _ (matEq_trans eq fac))

theorem gram_value (X m : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (sg : Γ ⊢[PRAAx] symmetric G b) (pg : Γ ⊢[PRAAx] positivePivots G b) :
    Γ ⊢[PRAAx] rationalEq (determinantValue pivotWeight (columns G X b m) b m (pairT G b))
      (determinant (metricGram G X b m) m) := by
  have fac := pairing_factor G _ _ X X b m (pd_factor_matEq G b sg pg)
  have det := embedded_determinant _ _ m (gram_cells pivotWeight _ _ _ _ _ fac)
  exact ((embed_eq_iff _ _).iffMp (det.eqTrans
    (weighted_gram_real_nonnegative _ _ _ _ _ hb).andE₁)).eqSymm

/-- The rational determinant form of the Cauchy–Schwarz inequality.
Neither family of columns needs to be independent. -/
theorem cauchy_schwarz (X Y m : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (sg : Γ ⊢[PRAAx] symmetric G b) (pg : Γ ⊢[PRAAx] positivePivots G b) :
    Γ ⊢[PRAAx] rationalLE
      (multiply (determinant (pairing G X Y b m) m) (determinant (pairing G X Y b m) m))
      (multiply (determinant (metricGram G X b m) m) (determinant (metricGram G Y b m) m)) :=
  rationalLE_congr (pairing_square X Y _ m sg pg (matEq_refl _ m m))
    (multiply_rationalEq_congr (gram_value X m hb sg pg) (gram_value Y m hb sg pg))
    (cross_gram_determinant_schwarz _ _ _ _ _ _ hb)

#print axioms pairing_square
#print axioms gram_value
#print axioms cauchy_schwarz

end LeanProofs.IPRA.Analysis.RationalMetricPairing
