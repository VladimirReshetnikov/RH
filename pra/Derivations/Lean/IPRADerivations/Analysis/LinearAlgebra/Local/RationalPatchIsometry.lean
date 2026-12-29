import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticePatch
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInvariantSubspace

/-! # Exact identities after a rational lattice change

A section T of V transports H to T H V. Intertwining by V pulls
back an invariant form even for a rectangular section. For a patched
shear this requires only the square-zero equation on the numerator. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalColumnDenominator (patchFactor)
open RationalCyclicAction (commutes)
open RationalIndependentColumns (complement)
open RationalInvariantSubspace (isometry_of_intertwine)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricTraceInequalities (isMetricIsometry)
open RationalRadicalConjugacy (embed shear)

variable {n : ℕ} {Γ : List (Fm PTm n)} {V T H K G X m r : PTm n}

theorem embed_isometry (vt : Γ ⊢[PRAAx] matEq (matMul V T m r m) (identityMat m) m m)
    (iso : Γ ⊢[PRAAx] isMetricIsometry G H m) :
    Γ ⊢[PRAAx] isMetricIsometry (metricGram G V m r) (embed T V H r m m) r := by
  refine isometry_of_intertwine ?_ iso
  unfold embed
  ipra_mat_mul [vt]

theorem embed_product (H K : PTm n)
    (vt : Γ ⊢[PRAAx] matEq (matMul V T m r m) (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (matMul (embed T V H r m m) (embed T V K r m m) r r r)
      (embed T V (matMul H K m m m) r m m) r r := by
  unfold embed
  ipra_mat_mul [vt]

theorem patchMove_inverse (p a k d : PTm n)
    (sq : Γ ⊢[PRAAx] matEq (matMul X X m m m) (zeroMat m m) m m) :
    let N := patchMove p a k d X m
    Γ ⊢[PRAAx] matEq (matMul (complement N m) (shear N m) m m m) (identityMat m) m m ⋏
      matEq (matMul (shear N m) (complement N m) m m m) (identityMat m) m m :=
  square_zero_patch_inverse p a (patchFactor p (a+k) d X m m) sq

theorem patchMove_isometry (p a k d : PTm n)
    (sq : Γ ⊢[PRAAx] matEq (matMul X X m m m) (zeroMat m m) m m)
    (iso : Γ ⊢[PRAAx] isMetricIsometry G H m) :
    let N := patchMove p a k d X m
    Γ ⊢[PRAAx] isMetricIsometry (metricGram G (complement N m) m m) (movedAction H N m) m :=
  embed_isometry (patchMove_inverse p a k d sq).andE₁ iso

theorem patchMove_product (p a k d H K : PTm n)
    (sq : Γ ⊢[PRAAx] matEq (matMul X X m m m) (zeroMat m m) m m) :
    let N := patchMove p a k d X m
    Γ ⊢[PRAAx] matEq (matMul (movedAction H N m) (movedAction K N m) m m m)
      (movedAction (matMul H K m m m) N m) m m :=
  embed_product H K (patchMove_inverse p a k d sq).andE₁

theorem patchMove_commutes (p a k d : PTm n)
    (sq : Γ ⊢[PRAAx] matEq (matMul X X m m m) (zeroMat m m) m m)
    (hk : Γ ⊢[PRAAx] commutes H K m) :
    let N := patchMove p a k d X m
    Γ ⊢[PRAAx] commutes (movedAction H N m) (movedAction K N m) m := by
  intro N
  unfold commutes at hk ⊢
  refine matEq_trans (patchMove_product p a k d H K sq)
    (matEq_trans ?_ (matEq_symm (patchMove_product p a k d K H sq)))
  unfold movedAction
  ipra_mat_mul [hk]

#print axioms embed_isometry
#print axioms embed_product
#print axioms patchMove_inverse
#print axioms patchMove_isometry
#print axioms patchMove_product
#print axioms patchMove_commutes

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
