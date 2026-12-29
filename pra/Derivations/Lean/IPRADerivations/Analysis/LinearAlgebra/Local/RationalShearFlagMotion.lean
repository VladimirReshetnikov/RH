import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShearFlag
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalInverseMotion

/-! # The same projector plane after fractional conjugation

In the equation on B the change is p⁻ᵉ B Z (U A B). In the
equation on U it is −p⁻ᵉ (U A B) Z U. The extra e digits on
U A B absorb both losses, and that block is unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1690000
set_option maxRecDepth 26500

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalIndependentColumns (complement)
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalRadicalConjugacy (compress embed shear)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p e k A m b r B C D U Z : PTm n}

theorem strongPlane.move (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] strongPlane p e k A m b r B C D U)
    (iz : Γ ⊢[PRAAx] integralRect p Z b r) :
    let M := fractionalMove p e B U Z m b r
    Γ ⊢[PRAAx] strongPlane p e k (movedAction A M m) m b r B C D U := by
  dsimp only [strongPlane,plane] at f ⊢
  ipra_obtain ⟨data,low⟩ := f
  ipra_obtain ⟨ib,ic,id,iu,cb,ud,cd,ub,part,ab,ua⟩ := data
  have l := divide_power_bound hp (integral_left hp (integralRect_matMul _ _ _ _ _ _ hp ib iz) low)
  have h := divide_power_bound hp (integral_right hp low (integralRect_matMul _ _ _ _ _ _ hp iz iu))
  refine .andI ?_ (of_equal hp ?_ low)
  · refine ipra_and [ib,ic,id,iu,cb,ud,cd,ub,part,of_equal hp ?_ (sum_bound hp ab l),
      of_equal hp ?_ (difference hp ua h)]
    all_goals unfold movedAction fractionalMove embed compress shear complement
    all_goals ipra_mat_expr [ub]
  · unfold movedAction fractionalMove embed compress shear complement
    ipra_mat_expr [ub]

theorem strongPlane.unmove (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] strongPlane p e k A m b r B C D U)
    (iz : Γ ⊢[PRAAx] integralRect p Z b r) :
    let M := fractionalMove p e B U Z m b r
    Γ ⊢[PRAAx] strongPlane p e k (matMul (matMul (complement M m) A m m m) (shear M m) m m m) m b r B C D U := by
  dsimp only
  ipra_rw [← inverse_action_code p e B U Z A m b r] using [subst_strongPlane]
  exact strongPlane.move hp f (RationalBlockTriangular.integralRect_matNeg _ _ _ _ hp iz)

#print axioms strongPlane.move
#print axioms strongPlane.unmove

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
