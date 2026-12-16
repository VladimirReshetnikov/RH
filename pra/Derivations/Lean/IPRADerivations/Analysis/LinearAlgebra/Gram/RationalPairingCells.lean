import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricPairing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalWeightedPairing
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalEmbeddedDeterminantNorm

/-! # Rational matrix pairings as weighted Gram tables

Use the same rational factor on both column families. The comparison
allows arbitrary rational representatives of the pairing entries. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalMetricPairing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalValueEquality (value_equal_of_code subst_valueEqual)
open GaussianScalarDeterminant (scalarCellsEqual scalarRowEqual)
open GaussianScalarRectangularDeterminant (subst_rectangularProduct)
open RationalGaussianEmbedding (embed_equal)
open RationalGramDiagonal (metric subst_metric)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)
open RationalWeightedPairing (weighted_pairing weighted_self)
open TerminalRowMinorGram (crossGram)
open TerminalRowWeightedGram (weightedGram subst_weightedGram subst_weightedAdjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pairing_cells (w : PTm 2) (A X Y b m x : PTm n)
    (eq : Γ ⊢[PRAAx] matEq A (pairing (metric w b x) X Y b m) m m) :
    Γ ⊢[PRAAx] scalarCellsEqual (matrix A m m)
      (crossGram w (matrix X b m) (matrix Y b m) b m x) m := by
  unfold crossGram
  ipra_enter [hi,hj] with [eq] using [scalarCellsEqual,scalarRowEqual,subst_cell,
    subst_valueEqual,subst_matrix,subst_rectangularProduct,subst_weightedAdjoint,
    subst_matEq,subst_pairing,subst_metric]
  exact value_equal_of_code ((matrix_lookup _ _ _ _ _ hi hj).eqTrans
    ((embed_equal _ _ (matEq_at eq hi hj)).eqTrans (weighted_pairing w _ _ _ _ _ _ _ hi hj)))

theorem gram_cells (w : PTm 2) (A X b m x : PTm n)
    (eq : Γ ⊢[PRAAx] matEq A (metricGram (metric w b x) X b m) m m) :
    Γ ⊢[PRAAx] scalarCellsEqual (matrix A m m)
      (weightedGram w (matrix X b m) b m x) m := by
  ipra_enter [hi,hj] with [eq] using [scalarCellsEqual,scalarRowEqual,subst_cell,
    subst_valueEqual,subst_matrix,subst_weightedGram,subst_matEq,subst_metricGram,subst_metric]
  exact value_equal_of_code ((matrix_lookup _ _ _ _ _ hi hj).eqTrans
    ((embed_equal _ _ (matEq_at eq hi hj)).eqTrans (weighted_self w _ _ _ _ _ _ hi hj)))

#print axioms pairing_cells
#print axioms gram_cells

end LeanProofs.IPRA.Analysis.RationalMetricPairing
