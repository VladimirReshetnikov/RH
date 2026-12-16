import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderPairing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderColumns
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalJacobiIndex

/-! # The index of a pairing after adjoining a border

The lifted columns have zero bottom component. Pairing them
against the pure border gives zero, so the remaining two
diagonal blocks determine the index. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.Analysis.RationalBorderMetric

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open RationalAbsoluteProduct (abs_congr abs_mul)
open RationalArgmin (rationalEq)
open RationalBlockMatrices (hcatMat blockDiagMat subst_hcatMat)
open RationalBlockTriangular (zeroMat matMul_zero_right subst_zeroMat)
open RationalBorderPairing (determinant_border)
open RationalDivision (rationalEq_trans rationalEq_of_eq rationalEq_multiply_congr)
open RationalMatrixAlgebra
open RationalMetricPairing (pairing)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def extend (X P b p q : PTm n) :=
  hcatMat (lift X b p q) (graph P b q) (b+q) p q

def frame (A b p q : PTm n) := extend A (zeroMat b q) b p q

ipra_subst extend [subst_hcatMat,subst_lift,subst_graph]
ipra_subst frame [subst_zeroMat]

theorem border_index (J C W P A b p q i w : PTm n)
    (hi : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant (pairing J W A b p) p)) (natCode i))
    (hw : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant C q)) (natCode w)) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant (pairing (blockDiagMat J C b q)
      (extend W P b p q) (frame A b p q) (b+q) (p+q)) (p+q))) (natCode (i*w)) := by
  have orth := matEq_trans (lift_left (Γ := Γ) J C W (zeroMat b q) (identityMat q) b q p q)
    (matMul_zero_right p b q _)
  have split := determinant_border (blockDiagMat J C b q) (lift W b p q) (graph P b q)
    (lift A b p q) (graph (zeroMat b q) b q) (b+q) p q orth
  have first := determinant_congr_matEq _ _ p (lift_left (Γ := Γ) J C W A (zeroMat q p) b q p p)
  have last := determinant_congr_matEq _ _ q (graph_zero (Γ := Γ) J C P b q)
  have product := rationalEq_trans split (rationalEq_multiply_congr first last)
  refine rationalEq_trans (abs_congr product) (rationalEq_trans (abs_mul _ _) ?_)
  exact rationalEq_trans (rationalEq_multiply_congr hi hw) (rationalEq_of_eq (natCode_multiply i w))

#print axioms border_index

end LeanProofs.IPRA.Analysis.RationalBorderMetric
