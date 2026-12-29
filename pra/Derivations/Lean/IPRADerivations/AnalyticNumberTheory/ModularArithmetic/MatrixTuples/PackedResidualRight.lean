import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameProjection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSums
import IPRADerivations.Core.Chain

/-! # Right multiplication by the residual of a frame

If A kills the frame V, then A (I − V L) = A for any L. This
continues to hold after composing A with a map preserving V. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p t m l A B V D : PTm n}

theorem mul_residual_of_zero (L : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] lt A (size p t m))
    (av : Γ ⊢[PRAAx] mul p t m l A V ≐ zero) :
    Γ ⊢[PRAAx] mul p t m m A (residual p m l V L) ≐ A := by
  have h := le_trans Common.one_le_two hp
  have z : Γ ⊢[PRAAx] mul p t m m A (mul p m l m V L) ≐ zero :=
    ipra_chain [← mul_assoc _ _ _ _ _ _ _ h, mul_eq _ _ _ _ av (.eqRefl L),zero_mul_matrix _ _ _ _ h]
  exact ipra_chain [← add_zero h (mul_lt _ _ _ _ _ h),add_comm _ _ _ _ h,
    ← add_eq _ _ _ z (.eqRefl _), ← mul_add _ _ _ _ _ _ h,
    mul_eq _ _ _ _ (.eqRefl A) (add_sub_left _ h (unit_lt _ h)),mul_unit hp ha]

theorem mul_kills_of_intertwine (hp : Γ ⊢[PRAAx] le one p)
    (av : Γ ⊢[PRAAx] mul p t m l A V ≐ zero)
    (bv : Γ ⊢[PRAAx] mul p m m l B V ≐ mul p m l l V D) :
    Γ ⊢[PRAAx] mul p t m l (mul p t m m A B) V ≐ zero :=
  ipra_chain [mul_assoc _ _ _ _ _ _ _ hp,mul_eq _ _ _ _ (.eqRefl A) bv,
    ← mul_assoc _ _ _ _ _ _ _ hp,mul_eq _ _ _ _ av (.eqRefl D),zero_mul_matrix _ _ _ _ hp]

#print axioms mul_residual_of_zero
#print axioms mul_kills_of_intertwine

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
