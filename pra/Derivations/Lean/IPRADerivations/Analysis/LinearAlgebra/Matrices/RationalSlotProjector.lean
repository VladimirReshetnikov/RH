import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotOperators
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedProjection

/-! # The mark used in a slot comparison is an orthogonal projector

Transfer central idempotence to the first isometric action. This uses
only the data shared by all row tests in the comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (args total permutation)
open RationalIndependentColumns (isometries subst_idempotent)
open RationalMatrixAlgebra (matEq_symm)
open RationalMetricTraceInequalities (orthProjector)
open RationalOrthogonalBasis (orthProjector_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c U V : PTm 2} {q p d f w H J m r x y S C G : PTm n}

theorem slot_projector (data : Γ ⊢[PRAAx] slotComparison c U V q p d f w H J m r x y S C)
    (iso : Γ ⊢[PRAAx] isometries U G (total q p d f) m x)
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) (permutation true)
      (total q p d f) m x (args q p d f)) :
    Γ ⊢[PRAAx] orthProjector G H m := by
  ipra_obtain ⟨hq,hp,hc,idem,h,_⟩ := data
  ipra_rw [one_mul] at idem using [subst_idempotent]
  exact orthProjector_congr_matEq (matEq_symm h)
    (central_projector hq hp iso act hc ((kernel_idempotent_iff c d f w hq hp).iffMp idem))

#print axioms slot_projector

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
