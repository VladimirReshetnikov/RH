import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMovedBlocks
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShearReduction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProductCode

/-! # Precision of the inverse shear motion

Negating the label and its solution reverses the shear. The full
action is controlled modulo p^k, the two diagonal blocks modulo
p^(a+k), and the lower left block is unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 24500

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (zeroMat matNeg matAdd integralRect_matNeg)
open RationalIndependentColumns (complement)
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalRadicalConjugacy (compress subst_compress embed shear)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a k m b r H W T B C D U Z R K : PTm n}

theorem solves_negative (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] solves p k H W T b r (matMul W R b b r) Z) :
    Γ ⊢[PRAAx] solves p k H W T b r (matMul W (matNeg R b r) b b r) (matNeg Z b r) := by
  refine .andI (integralRect_matNeg _ _ _ _ hp h.andE₁) (of_equal hp ?_ (symmAt hp h.andE₂))
  ipra_mat_expr

theorem inverse_action_code (p a B U Z K m b r : PTm n) :
    let M := fractionalMove p a B U Z m b r
    Γ ⊢[PRAAx] movedAction K (fractionalMove p a B U (matNeg Z b r) m b r) m ≐
      matMul (matMul (complement M m) K m m m) (shear M m) m m m := by
  dsimp only [movedAction]
  apply product_code
  unfold shear complement fractionalMove embed
  ipra_mat_expr

theorem inverse_motion (hp : Γ ⊢[PRAAx] prime p)
    (ik : Γ ⊢[PRAAx] integralRect p K m m)
    (ib : Γ ⊢[PRAAx] integralRect p B m b) (ic : Γ ⊢[PRAAx] integralRect p C b m)
    (id : Γ ⊢[PRAAx] integralRect p D m r) (iu : Γ ⊢[PRAAx] integralRect p U r m)
    (ir : Γ ⊢[PRAAx] integralRect p R b r)
    (ub : Γ ⊢[PRAAx] matEq (matMul U B r m b) (zeroMat r b) r b)
    (cb : Γ ⊢[PRAAx] matEq (matMul C B b m b) (identityMat b) b b)
    (ud : Γ ⊢[PRAAx] matEq (matMul U D r m r) (identityMat r) r r)
    (part : Γ ⊢[PRAAx] matEq (matAdd (matMul B C m b m) (matMul D U m r m) m m) (identityMat m) m m)
    (corner : Γ ⊢[PRAAx] bound p (compress U B K m r b) r b (ZT.ofNat (a+(a+k))))
    (eq : let W := compress C B K m b b
      let T := compress U D K m r r
      Γ ⊢[PRAAx] solves p (a+k) (pw p a) W T b r (matMul W R b b r) Z) :
    let M := fractionalMove p a B U Z m b r
    let L := matMul (matMul (complement M m) K m m m) (shear M m) m m m
    Γ ⊢[PRAAx] integralRect p L m m ⋏
      modAt p k L (matMul K (complement (embed B U R m b r) m) m m m) m m ⋏
      modAt p (a+k) (compress C B L m b b) (compress C B K m b b) b b ⋏
      modAt p (a+k) (compress U D L m r r) (compress U D K m r r) r r ⋏
      matEq (compress U B L m r b) (compress U B K m r b) r b := by
  have e := inverse_action_code (Γ := Γ) p a B U Z K m b r
  dsimp only at e eq ⊢
  have neg := solves_negative hp eq
  have reduced := shear_reduction hp ik ib ic id iu (integralRect_matNeg _ _ _ _ hp ir)
    part corner (clear_fractionalMove a B U (matNeg Z b r) m b r hp) neg
  have blocks := moved_blocks hp neg.andE₁ ub cb ud corner
  ipra_rw [← e] using [subst_integralRect,subst_modAt,subst_compress,subst_matEq]
  refine .andI reduced.andE₁ (.andI (congrAt hp reduced.andE₂ (matEq_refl _ _ _) ?_) blocks)
  unfold shear complement embed
  ipra_mat_expr

#print axioms solves_negative
#print axioms inverse_action_code
#print axioms inverse_motion

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
