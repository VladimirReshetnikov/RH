import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderScale
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLocalBlockGram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnitColumnEnergy

/-! # Summing unit-column errors before proving the frame is invertible -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open RationalArgmin (rationalLE)
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_id isBlockAlgMat_sub
  isBlockAlgMat_scale)
open RationalBorderScale (border)
open RationalMatrixTraceAndProjectors (matSub)
open RationalProjectedEnergy (blockNorm unitEnergyBound hsNormSq_le_of_unit_columns)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (basisTraceGram)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C h U Y N : PTm n}

theorem frame_error (t : PTm n) (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (reg : Γ ⊢[PRAAx] isBlockAlgMat E a U U h Y)
    (cols : Γ ⊢[PRAAx] unitEnergyBound (basisTraceGram E C h)
      (matSub Y (border t (U*h)) (U*h) (U*h)) U U h N) :
    Γ ⊢[PRAAx] rationalLE
      (blockNorm (basisTraceGram E C h) (matSub Y (border t (U*h)) (U*h) (U*h)) U h)
      (natCode (U*N)) := by
  unfold traceBasis at b
  ipra_rcases b as ⟨hh,star,_,_,unit,d⟩
  have nz := symmetric_positive_nonzero _ _ d.andE₁ d.andE₂.andE₁
  have id := isBlockAlgMat_id E a U h star.andE₁.andE₁
  exact hsNormSq_le_of_unit_columns star hh unit nz
    (isBlockAlgMat_sub reg (isBlockAlgMat_scale (natCode t) id)) cols

#print axioms frame_error

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
