import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTransitionWidths
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePlaneRank

/-! # Projected generators of a single trace cell

The reverse tail puts the projected rank within the cell allowance.
The rank also fits in the ambient dimension, so both truncations
in the stored generator count are exact. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.FrameModel

open_ipra
open RationalIntegralPlane (jointProjection standardColumns)
open RationalIntegralProjection (rank)
open RationalMatrixAlgebra (matMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {z : FrameModel n} {l : TraceLift n}
variable {g u f X j : PTm n}

def imageRank (z : FrameModel n) (g u h X : PTm n) :=
  let a := u*h
  let k := z.blocks*h
  let C := jointProjection z.chart k h a
  rank (matMul (matMul C X (k+h) a a) (standardColumns (g*h) h k a) (k+h) a k) (k+h) k

theorem cell_count
    (count : l.m = TraceLift.firstWidth (z.imageRank g u (two*f) X) (u*(two*f)) (two*j*f))
    (room : Γ ⊢[PRAAx] le (z.imageRank g u (two*f) X) (two*j*f)) :
    Γ ⊢[PRAAx] l.m ≐ z.imageRank g u (two*f) X ⋏ le l.m (two*j*f) := by
  rw [count]
  unfold imageRank at room
  have eq := TraceLift.image_width room
  exact .andI eq (le_congr eq.eqSymm (.eqRefl _) room)

#print axioms cell_count

end LeanProofs.IPRA.Analysis.PairedDiscriminants.FrameModel
