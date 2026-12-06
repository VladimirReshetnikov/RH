import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCofinalPrincipalLevel

/-! Rational size bounds for the actual scaled argument of the
logarithm in the final level target. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinalLevelScaledArgument

open_ipra
open PrimeRemainderCofinalPrincipalLevel (cofinalBase windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrincipalLevelComputedNorm (normData principalProduct principal_product_bounds)
open PrincipalLevelModulus (progressionModulus)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- If R/S represents the root discriminant and P/T represents
twice pi, the scaled logarithm has argument (MRT)/(SP).
The two comparisons use one common denominator. -/
theorem argument_bounds (b M R S P T : PTm n)
    (Mlo : Γ ⊢[PRAAx] le (pw b (num 20)) M) (Mhi : Γ ⊢[PRAAx] le M (pw b (num 22)))
    (Rlo : Γ ⊢[PRAAx] le S R) (Rhi : Γ ⊢[PRAAx] le R (b*S))
    (Plo : Γ ⊢[PRAAx] le T P) (Phi : Γ ⊢[PRAAx] le P (b*T)) :
    Γ ⊢[PRAAx] le (pw b (num 19)*(S*P)) (M*R*T) ⋏
      le (M*R*T) (pw b (num 23)*(S*P)) := by
  have lower : Γ ⊢[PRAAx] le (pw b (num 19)*(S*P)) (pw b (num 20)*S*T) := by
    have exactScale : Γ ⊢[PRAAx] pw b (num 19)*(S*(b*T)) ≐ pw b (num 20)*S*T :=
      (show Γ ⊢[PRAAx] pw b (num 19)*(S*(b*T)) ≐ (pw b (num 19)*b)*S*T by ipra_ring).eqTrans
        (congrMul (congrMul (pw_succ b (num 19)).eqSymm (.eqRefl _)) (.eqRefl _))
    exact le_congr (.eqRefl _) exactScale (mul_le_mul_left (pw b (num 19)) (mul_le_mul_left S Phi))
  have upper : Γ ⊢[PRAAx] le (M*R*T) (pw b (num 23)*(S*P)) := by
    have exactScale : Γ ⊢[PRAAx] pw b (num 22)*(b*S)*P ≐ pw b (num 23)*(S*P) :=
      (show Γ ⊢[PRAAx] pw b (num 22)*(b*S)*P ≐ (pw b (num 22)*b)*(S*P) by ipra_ring).eqTrans
        (congrMul (pw_succ b (num 22)).eqSymm (.eqRefl _))
    exact le_congr (.eqRefl _) exactScale (Common.mul_le_mul (Common.mul_le_mul Mhi Rhi) Plo)
  exact .andI (le_trans lower (mul_le_mul_right T (Common.mul_le_mul Mlo Rlo))) upper

variable {Δ : List (Fm PTm 1)}

/-- The product of the two primes selected at the actual cofinal
base supplies both multiplicative bounds. -/
theorem cofinal_argument_bounds (s : Inputs) (x t R S P T : PTm 1)
    (pair : Δ ⊢[PRAAx] normData s.twist (progressionModulus s.leftModulus s.twist x)
      (cofinalBase s x t) (windowWidth s x t))
    (Rlo : Δ ⊢[PRAAx] le S R) (Rhi : Δ ⊢[PRAAx] le R (cofinalBase s x t*S))
    (Plo : Δ ⊢[PRAAx] le T P) (Phi : Δ ⊢[PRAAx] le P (cofinalBase s x t*T)) :
    let b := cofinalBase s x t
    let M := principalProduct s.twist (progressionModulus s.leftModulus s.twist x) b (windowWidth s x t)
    Δ ⊢[PRAAx] le (pw b (num 19)*(S*P)) (M*R*T) ⋏ le (M*R*T) (pw b (num 23)*(S*P)) := by
  have bound := principal_product_bounds _ _ _ _ pair
  exact argument_bounds _ _ R S P T bound.andE₁ bound.andE₂ Rlo Rhi Plo Phi

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinalLevelScaledArgument
