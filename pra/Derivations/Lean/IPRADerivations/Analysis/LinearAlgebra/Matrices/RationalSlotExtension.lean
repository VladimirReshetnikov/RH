import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalExtendedTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotColumnRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotProductTests

/-! # Transporting an entire family of product tests to ambient actions

The exponent bounds come from the two smaller spaces and are
unchanged by this step. Each generator is extended just once.
The two ambient dimensions can be different. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open RationalCyclicAction (subst_power)
open RationalInvariantSubspace (extension traceColumn_powers subst_extension)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {U V : PTm 2}
  {q p d f Z A T A' T' B L B' L' m l r s x y N K : PTm n}

theorem slotProductRows_of_extension
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (ret : Γ ⊢[PRAAx] matEq (matMul L B r m r) (identityMat r) r r)
    (ret' : Γ ⊢[PRAAx] matEq (matMul L' B' s l s) (identityMat s) s s)
    (rows : Γ ⊢[PRAAx] slotProductRows U V q p d f Z
      (extension B L A m r) (extension B L T m r)
      (extension B' L' A' l s) (extension B' L' T' l s) m l x y N K) :
    Γ ⊢[PRAAx] slotProductRows (RationalInvariantSubspace.action U) (RationalInvariantSubspace.action V)
      q p d f Z A T A' T' r s (RationalInvariantSubspace.data B L m r x)
      (RationalInvariantSubspace.data B' L' l s y) N K := by
  unfold slotProductRows slotProductAt
  ipra_enter [hi,hj] with [hq,hp,ret,ret',rows] using [subst_matEq,subst_matMul,subst_identityMat,
    subst_slotProductRows,subst_slotOperatorRows,subst_power,subst_extension,RationalInvariantSubspace.subst_data]
  exact slotOperatorRows_of_columns hq hp (traceColumn_powers U _ _ _ _ _ _ ret)
    (traceColumn_powers V _ _ _ _ _ _ ret') (slotProductRows_at rows hi hj)

#print axioms slotProductRows_of_extension

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
