import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStackVolume
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStackReorder
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalReplaceRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalChartTail
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameAdjust

/-! # The volume of the constraint and target rows

Reorder the chart to place the frame coordinates last and replace
them by the constraint and negative rows of the first chart.
On the pulled frame the replacement has the unscaled product as
its matrix. Reordering the result gives the stacked lift equations. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open GaussianRationalL1 (scalarAbs)
open RationalAbsoluteProduct (abs_congr abs_mul)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (zeroMat)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_multiply_congr rationalEq_refl)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p h d r N Y : PTm n}

def targetRows (x z : Coordinates n) (p h d r : PTm n) :=
  vcatMat (x.system z r r d) (z.exchangeWith x p h d) (r+r) (p+h) d

theorem chart_volume (x z : Coordinates n) (dim : Γ ⊢[PRAAx] d ≐ p+h+(r+r))
    (nz : Γ ⊢[PRAAx] nonzero (determinant (z.chart p h d r) d))
    (top : Γ ⊢[PRAAx] matEq (matMul (z.front p d r) Y (p+r) d (r+h)) (zeroMat (p+r) (r+h)) (p+r) (r+h))
    (bot : Γ ⊢[PRAAx] matEq (matMul (z.tailRows h d r) Y (r+h) d (r+h)) (identityMat (r+h)) (r+h) (r+h))
    (prod : Γ ⊢[PRAAx] nonzero (determinant (x.products Y N h r d) (r+h))) :
    let B := matMul (vcatMat x.constraint x.negPart r h d) Y (r+h) d (r+h)
    let S := x.targetRows z p h d r
    Γ ⊢[PRAAx] nonzero (determinant S d) ⋏ rationalEq (scalarAbs (determinant S d))
      (multiply (scalarAbs (determinant B (r+h))) (scalarAbs (determinant (z.chart p h d r) d))) := by
  intro B S
  have front := reorder_gram z.pos z.negPart z.constraint z.dual p h r d dim
  have rear := reorder_gram z.pos x.negPart z.constraint x.constraint p h r d dim
  have swap := matEq_trans (matEq_symm rear)
    (reorder_constraints z.pos x.negPart z.constraint x.constraint p h r d dim)
  have norm := nonzero_of_gram nz front
  have size : Γ ⊢[PRAAx] d ≐ p+r+(r+h) := dim.eqTrans (by ipra_ring)
  have replace := replace_rows (P := vcatMat x.constraint x.negPart r h d) size norm top bot
  have both := (nonzero_multiply_iff _ _).iffMpr (.andI (x.adjust_nonzero prod) norm)
  refine .andI (nonzero_of_gram (nonzero_of_rationalEq both replace) swap) ?_
  refine rationalEq_trans (rationalEq_symm (volume_of_gram swap))
    (rationalEq_trans (abs_congr replace) (rationalEq_trans (abs_mul _ _) ?_))
  exact rationalEq_multiply_congr (rationalEq_refl _) (rationalEq_symm (volume_of_gram front))

#print axioms chart_volume

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
