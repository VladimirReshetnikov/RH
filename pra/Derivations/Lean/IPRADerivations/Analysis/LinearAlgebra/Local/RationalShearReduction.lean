import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShearChange
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShearEmbedding
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaneSurjectivity

/-! # Reduction of a shear in a complementary frame

One lower-left bound controls both diagonal defects and the
quadratic error. The upper-right block is unrestricted. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 22500

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd integralRect_matAdd)
open RationalIndependentColumns (complement)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalMatrixValuation
open RationalRadicalConjugacy (embed compress shear)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a k m b r K B C D U Z R M : PTm n}

theorem shear_corner_bound (hp : Γ ⊢[PRAAx] prime p)
    (ib : Γ ⊢[PRAAx] integralRect p B m b) (iu : Γ ⊢[PRAAx] integralRect p U r m)
    (iz : Γ ⊢[PRAAx] integralRect p Z b r)
    (corner : Γ ⊢[PRAAx] bound p (compress U B K m r b) r b (ZT.ofNat k)) :
    let X := embed B U Z m b r
    Γ ⊢[PRAAx] bound p (matMul (matMul X K m m m) X m m m) m m (ZT.ofNat k) := by
  have h := integral_left hp ib (integral_left hp iz corner)
  refine of_equal hp ?_ (integral_right hp (integral_right hp h iz) iu)
  unfold embed compress
  ipra_mat_mul

theorem shear_reduction (hp : Γ ⊢[PRAAx] prime p)
    (ik : Γ ⊢[PRAAx] integralRect p K m m)
    (ib : Γ ⊢[PRAAx] integralRect p B m b) (ic : Γ ⊢[PRAAx] integralRect p C b m)
    (id : Γ ⊢[PRAAx] integralRect p D m r) (iu : Γ ⊢[PRAAx] integralRect p U r m)
    (ir : Γ ⊢[PRAAx] integralRect p R b r)
    (part : Γ ⊢[PRAAx] matEq (matAdd (matMul B C m b m) (matMul D U m r m) m m) (identityMat m) m m)
    (corner : Γ ⊢[PRAAx] bound p (compress U B K m r b) r b (ZT.ofNat (a+(a+k))))
    (hm : Γ ⊢[PRAAx] matEq (scaleMat (natCode (pw p a)) M m m) (embed B U Z m b r) m m)
    (eq : let W := compress C B K m b b
      let T := compress U D K m r r
      Γ ⊢[PRAAx] solves p (a+k) (pw p a) W T b r (matMul W R b b r) Z) :
    let K' := matMul (matMul (shear M m) K m m m) (complement M m) m m m
    let Y := embed B U R m b r
    Γ ⊢[PRAAx] integralRect p K' m m ⋏ modAt p k K' (matMul K (shear Y m) m m m) m m := by
  have kb := lowerAt (le_add_left _ _) (stable_columns hp id part corner)
  have uk := lowerAt (le_add_left _ _) (stable_rows hp ic part corner)
  have small := shear_corner_bound hp ib iu eq.andE₁ corner
  have label := embed_shear_equation hp ib iu eq.andE₁ ir kb uk eq.andE₂
  have h := shear_change hp hm label small
  have iy := integralRect_matAdd _ _ _ _ _ hp (integralRect_identityMat p m hp) (embed_integral hp ib iu ir)
  have i := integralRect_matMul _ _ _ _ _ _ hp ik iy
  exact .andI (integral_of_bound hp (wellFormedRect_matMul _ _ _ _ _)
    (from_difference hp (lowerAt (zero_le _) h) (of_integral hp i))) h

#print axioms shear_corner_bound
#print axioms shear_reduction

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
