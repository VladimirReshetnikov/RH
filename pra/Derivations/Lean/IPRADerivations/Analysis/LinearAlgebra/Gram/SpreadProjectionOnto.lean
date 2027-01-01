import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadProjectionPairing
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadProjectorSize

/-! The pivot frame gives an orthogonal projection even when the
generating table has dependent columns or rank zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectionPairing

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination (shape)
open SpreadPivotCoordinates (frame_shape frame_rank)
open SpreadProjectorSize (onto)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem of_onto (A M N : PTm n) (hA : Γ ⊢[PRAAx] shape A M N) :
    Γ ⊢[PRAAx] orthogonal (onto A M N) M :=
  of_frame _ _ _ (frame_shape _ _ _) (frame_rank _ _ _ hA)

#print axioms of_onto

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectionPairing
