import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairMotion
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairAction

/-! # Dual test rows for a moving pair of columns

The dual change of coordinates multiplies the stacked forms on
the left. Its row formula uses the definition of the tests alone.
Nonsingularity enters when cancelling the trace metric. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (vcatMat)
open RationalDivision (rationalEq_refl)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq)
open RationalLocalOptimalCarry (transpose_transpose)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSelectedTests (forms selected_rows pair_action_rows)
open RationalStarAlgebraTraceForm (blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H h N F Z W L T : PTm n}

theorem motion_rows (s : TracePair n) (move : Γ ⊢[PRAAx] s.motion H h N F Z W L) :
    let b := s.v*h
    let S := scaleMat (natCode N) (s.trace h) h h
    Γ ⊢[PRAAx] matEq (forms H (s.tests h) b (two*h))
      (matMul (blockMetric (ratInv (s.trace h) h) two h)
        (vcatMat (matMul S L h h b) (matMul S (matMul L F h b b) h h b) h h b)
        (two*h) (two*h) b) (two*h) b := by
  intro b S
  dsimp only [motion] at move
  ipra_rcases move as ⟨columns,iso,image,row,_unit⟩
  let D := blockMetric (ratInv (s.trace h) h) two h
  let e := two*h
  exact matEq_trans (selected_rows H s.Y (transpose D e e) b e e)
    (matEq_trans (matMul_congr_left _ e e b (transpose_transpose D e e))
      (matMul_congr_right D e e b (pair_action_rows iso image row columns)))

theorem cancel_scaled_rows (N L b : PTm n) (nz : Γ ⊢[PRAAx] nonzero (determinant T h)) :
    Γ ⊢[PRAAx] matEq (matMul (ratInv T h) (matMul (scaleMat (natCode N) T h h) L h h b) h h b)
      (scaleMat (natCode N) L h b) h b := by
  let R := ratInv T h
  have undo := matEq_trans (matEq_symm (matMul_assoc R T L h h h b))
    (matEq_trans (matMul_congr_left L h h b (ratInv_mul_left T h nz)) (matMul_id_left L h b))
  exact matEq_trans (matMul_congr_right R h h b (scaleMat_mul_right _ T L h h b))
    (matEq_trans (scaleMat_mul_left _ R _ h h b) (scaleMat_congr_matEq (rationalEq_refl _) undo))

#print axioms motion_rows
#print axioms cancel_scaled_rows

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
