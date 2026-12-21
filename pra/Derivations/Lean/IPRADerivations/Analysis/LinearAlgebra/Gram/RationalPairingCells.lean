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
open GaussianRightMapCode (right_map_rectangular)
open GaussianScalarDeterminant (scalarCellsEqual)
open RationalGramDiagonal (metric)
open RationalMatrixAlgebra (matEq matrix_eq_iff scalarCellsEqual_of_code)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalRowSpanGaussianEmbedding (matrix)
open RationalWeightedPairing (weighted_product)
open TerminalRowMinorGram (crossGram)
open TerminalRowWeightedGram (weightedGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pairing_cells (w : PTm 2) (A X Y b m x : PTm n)
    (eq : Γ ⊢[PRAAx] matEq A (pairing (metric w b x) X Y b m) m m) :
    Γ ⊢[PRAAx] scalarCellsEqual (matrix A m m)
      (crossGram w (matrix X b m) (matrix Y b m) b m x) m :=
  scalarCellsEqual_of_code m (((matrix_eq_iff _ _ _ _).iffMpr eq).eqTrans
    ((weighted_product w X Y b m x).eqTrans (right_map_rectangular _ _ b m)))

theorem gram_cells (w : PTm 2) (A X b m x : PTm n)
    (eq : Γ ⊢[PRAAx] matEq A (metricGram (metric w b x) X b m) m m) :
    Γ ⊢[PRAAx] scalarCellsEqual (matrix A m m)
      (weightedGram w (matrix X b m) b m x) m :=
  scalarCellsEqual_of_code m (((matrix_eq_iff _ _ _ _).iffMpr eq).eqTrans
    (weighted_product w X X b m x))

#print axioms pairing_cells
#print axioms gram_cells

end LeanProofs.IPRA.Analysis.RationalMetricPairing
