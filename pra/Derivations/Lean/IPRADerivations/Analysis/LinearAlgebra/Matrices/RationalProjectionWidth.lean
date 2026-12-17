import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionMoments
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDiscardedProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEnergyRate
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.GeometricSequenceDecay

/-! # The two projection estimates force a lower bound on the dimension

Taking the identity as source projector retains every source column.
The dimension comparison therefore applies before any cyclic selection. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.ProjectionData

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open GeometricSequenceDecay (one_le_rank)
open RationalMatrixAlgebra (matMul identityMat matMul_id_left)
open RationalMatrixTraceAndProjectors (matTrace matTrace_id)
open RationalMetricTraceInequalities (orthProjector selfAdjoint_id)
open RationalNaturalScaling (nat_nonzero)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D D' : ProjectionData n}
  {U : PTm 2} {G H E F A m s b N x v : PTm n}

/-- Compare the trace of the product projector directly with the source width. -/
theorem width_rate
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (prod : Γ ⊢[PRAAx] orthProjector G (matMul E F m m m) m)
    (tr : Γ ⊢[PRAAx] matTrace (matMul E F m m m) m ≐ natCode v)
    (hb : Γ ⊢[PRAAx] le (num 1000) b)
    (first : Γ ⊢[PRAAx] D.estimates U G H E A m s b N x)
    (second : Γ ⊢[PRAAx] D'.estimates U G H F A m s b N x)
    (ref : Γ ⊢[PRAAx] D.reference U G H A m s x) :
    Γ ⊢[PRAAx] le (num 199*s) (num 200*v) := by
  have pos : Γ ⊢[PRAAx] le one b := le_trans (by ipra_le!) hb
  have id : Γ ⊢[PRAAx] orthProjector H (identityMat s) s :=
    .andI (matMul_id_left _ _ _) (selfAdjoint_id _ _)
  have near := ProjectionData.near gs hs hp first ref
  have left := loss gs gp hs hp pos first
  have right := loss gs gp hs hp pos second
  have full := retained_two gs gp hs hp left.andE₁ prod id (matTrace_id s) (le_refl _) pos near
    left.andE₂ right.andE₂
  exact projected_rate gs gp hs hp prod id tr hb (by ipra_le!) near full

theorem trace_nonzero {P : PTm n} (hs : Γ ⊢[PRAAx] le one s)
    (tr : Γ ⊢[PRAAx] matTrace P m ≐ natCode v)
    (rate : Γ ⊢[PRAAx] le (num 199*s) (num 200*v)) :
    Γ ⊢[PRAAx] nonzero (matTrace P m) := by
  ipra_rw [tr] using [subst_nonzero]
  exact nat_nonzero v (one_le_rank _ _ _ _ (by ipra_le!) hs rate)

#print axioms width_rate
#print axioms trace_nonzero

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.ProjectionData
