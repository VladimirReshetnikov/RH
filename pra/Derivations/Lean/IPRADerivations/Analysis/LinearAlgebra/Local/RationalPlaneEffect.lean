import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShearEffect
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShearReduction

/-! # A shear effect from the rectangular equation on a plane

The lower-left block controls both the linear and quadratic terms.
The embedding is square-zero because the quotient map kills the plane.
No integrality assumption on the ambient action is needed at this step. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 19500

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalMatrixValuation (bound lowerAt)
open RationalRadicalConjugacy (embed compress)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a e k s A m b r K B C D U Z R : PTm n}

theorem shearEffect.of_plane (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] plane p e s A m b r B C D U)
    (corner : Γ ⊢[PRAAx] bound p (compress U B K m r b) r b (ZT.ofNat (a+(a+k))))
    (ir : Γ ⊢[PRAAx] integralRect p R b r)
    (eq : let W := compress C B K m b b
      let T := compress U D K m r r
      Γ ⊢[PRAAx] solves p (a+k) (pw p a) W T b r (matMul W R b b r) Z) :
    Γ ⊢[PRAAx] shearEffect p a k K (embed B U Z m b r) (embed B U R m b r) m := by
  unfold plane at f
  ipra_obtain ⟨ib,ic,id,iu,_,_,_,ub,part,_⟩ := f
  have kb := lowerAt (le_add_left _ _) (stable_columns hp id part corner)
  have uk := lowerAt (le_add_left _ _) (stable_rows hp ic part corner)
  have label := embed_shear_equation hp ib iu eq.andE₁ ir kb uk eq.andE₂
  have small := shear_corner_bound hp ib iu eq.andE₁ corner
  unfold shearEffect
  refine ipra_and [embed_integral hp ib iu eq.andE₁,embed_integral hp ib iu ir,?_,label,small]
  unfold embed
  ipra_mat_expr [ub]

#print axioms shearEffect.of_plane

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
