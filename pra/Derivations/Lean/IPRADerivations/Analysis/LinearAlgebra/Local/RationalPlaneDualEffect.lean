import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShearEffect
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalInverseCorner
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalChartCorrection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShearReduction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSmithFrame

/-! # The dual shear effect from one finite inverse test

On a split plane, the depth of the lower-left corner passes to
the inverse. Thus a single test of the pairing supplies both
the reverse linear congruence and the missing quadratic bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1030000
set_option maxRecDepth 20500

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose)
open RationalMatrixAlgebra
open RationalMatrixTranspose (integralRect_transpose transpose_matMul transpose_transpose
  transpose_identityMat)
open RationalMatrixValuation
open RationalRadicalConjugacy (embed compress)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p a k s e K L A m b r B C D U Z Y : PTm n}

theorem inverse_at_flip (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] le one s)
    (ik : Γ ⊢[PRAAx] integralRect p K m m) (il : Γ ⊢[PRAAx] integralRect p L m m)
    (kl : Γ ⊢[PRAAx] modAt p s (matMul K L m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] modAt p s (matMul L K m m m) (identityMat m) m m := by
  ipra_obtain ⟨_,_,zk,zl⟩ := corrected_inverse hp hs il kl
  exact congrAt hp (rightAt hp (symmAt hp zl) ik) (matEq_refl _ _ _) zk

theorem inverse_at_transpose (hp : Γ ⊢[PRAAx] prime p)
    (kl : Γ ⊢[PRAAx] modAt p s (matMul (transpose K m m) L m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] modAt p s (matMul (transpose L m m) K m m m) (identityMat m) m m := by
  refine congrAt hp (transposeAt hp kl) ?_ (transpose_identityMat m)
  exact matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm (transpose_transpose _ _ _)))
    (matEq_symm (transpose_matMul _ _ _ _ _))

theorem shearEffect.plane_dual (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (ik : Γ ⊢[PRAAx] integralRect p K m m) (il : Γ ⊢[PRAAx] integralRect p L m m)
    (f : Γ ⊢[PRAAx] plane p e (a+k) A m b r B C D U)
    (iz : Γ ⊢[PRAAx] integralRect p Z b r)
    (corner : Γ ⊢[PRAAx] bound p (compress U B K m r b) r b (ZT.ofNat (a+(a+k))))
    (kl : Γ ⊢[PRAAx] modAt p (a+(a+k)) (matMul (transpose K m m) L m m m) (identityMat m) m m)
    (h : Γ ⊢[PRAAx] shearEffect p a k K (embed B U Z m b r) Y m) :
    Γ ⊢[PRAAx] shearEffect p a k L (dualMove (embed B U Z m b r) m) (dualMove Y m) m := by
  unfold plane at f
  ipra_obtain ⟨ib,ic,id,iu,cb,_,_,ub,part,_,_⟩ := f
  have depth := le_add_left (Γ := Γ) (a+k) a
  have hs := le_trans hk (le_trans (le_add_left k a) depth)
  have lk := inverse_at_flip hp hs (integralRect_transpose _ _ _ _ ik) il kl
  have c := inverse_corner hp hs ib ic id iu (integralRect_transpose _ _ _ _ il)
    part cb ub (inverse_at_transpose hp kl) corner
  exact shearEffect.dual hp il (lowerAt depth kl) (lowerAt depth lk)
    (shear_corner_bound hp ib iu iz c) h

#print axioms inverse_at_flip
#print axioms inverse_at_transpose
#print axioms shearEffect.plane_dual

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
