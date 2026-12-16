import IPRADerivations.Core.OrderTactics
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicPool

/-! # Fractional rank loss for long cyclic periods -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6700

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalMatrixAlgebra
open RationalIndependentColumns (selectedRank selectedProjector selected_projector fixes_selected)
open RationalOrthogonalBasis (absorbCols_kernel_complement absorbGain_le_cols positivePivots_zero)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalMetricTraceInequalities (orthProjector)
open RationalMatrixTraceAndProjectors (matTrace)
open GaussianRationalSyntheticBounds (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem fraction_loss {i a s f R : PTm n} (hi : Γ ⊢[PRAAx] le one i)
    (room : Γ ⊢[PRAAx] le (R*f) i) (trace : Γ ⊢[PRAAx] le (i*s) (i*a+f*s)) :
    Γ ⊢[PRAAx] le (R*s) (R*a+s) := by
  apply Common.mul_cancel_le hi
  ipra_le 𝔞 R * sl trace + 𝔞 s * sl room

theorem retained_fraction (H T s i f R : PTm n)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hi : Γ ⊢[PRAAx] le one i) (e : Γ ⊢[PRAAx] commuting T s f)
    (per : Γ ⊢[PRAAx] periodic T s i f) (tr : Γ ⊢[PRAAx] traceBound T s i f s)
    (hr : Γ ⊢[PRAAx] le one R) (room : Γ ⊢[PRAAx] le (R*f) i) :
    Γ ⊢[PRAAx] le (monus R one*s) (R*retained H T s f) := by
  have loss := fraction_loss hi room (retained_rank H T s i f s hs hp hi e per tr)
  have eq := eq_add_of_le hr
  exact RationalPrimeValuationOrder.le_of_add_le_add_left
    (le_congr ((congrMul eq (.eqRefl _)).eqTrans (by ipra_ring)) (add_comm _ _) loss)

#print axioms retained_fraction

end LeanProofs.IPRA.Analysis.RationalCyclicAction
