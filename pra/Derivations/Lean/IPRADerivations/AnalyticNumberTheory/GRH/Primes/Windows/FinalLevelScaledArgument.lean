import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCofinalPrincipalLevel
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.FinalLevelTargetPower

/-! Rational size bounds for the actual scaled argument of the
logarithm in the final level target. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinalLevelScaledArgument

open_ipra
open FinalLevelTargetPower (levelPower scaledExponent)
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

/-- At the clearing exponent `2*f`, the root discriminant contributes
the absolute discriminant `D` raised to `m-1`. -/
def discriminantNumerator (m f M D T : PTm n) : PTm n :=
  pw (M*T) (scaledExponent m f)*pw D (pred m)

/-- The denominator of the powered scaled argument when `P/T`
represents twice pi. -/
def discriminantDenominator (m f P : PTm n) : PTm n :=
  pw P (scaledExponent m f)

/-- The two powered fractions agree by cross-multiplication whenever
the supplied rational root satisfies its exact power equation. -/
theorem discriminant_fraction (m f M D R S P T : PTm n)
    (root : Γ ⊢[PRAAx] pw R (levelPower f) ≐ D*pw S (levelPower f)) :
    Γ ⊢[PRAAx] discriminantNumerator m f M D T*pw (S*P) (scaledExponent m f) ≐
      pw (M*R*T) (scaledExponent m f)*discriminantDenominator m f P := by
  let J := pred m
  let E := levelPower f
  let K := scaledExponent m f
  have rPower : Γ ⊢[PRAAx] pw R K ≐ pw D J*pw S K :=
    (pw_pow R E J).eqSymm.eqTrans
      ((congrAp2 powF (.eqRefl J) root).eqTrans
        ((pw_mul_bases D (pw S E) J).eqTrans (congrMul (.eqRefl _) (pw_pow S E J))))
  have rearrange : Γ ⊢[PRAAx] M*R*T ≐ (M*T)*R := by ipra_ring
  have read : Γ ⊢[PRAAx] pw (M*R*T) K ≐ pw (M*T) K*(pw D J*pw S K) :=
    (congrAp2 powF (.eqRefl K) rearrange).eqTrans
      ((pw_mul_bases (M*T) R K).eqTrans (congrMul (.eqRefl _) rPower))
  exact (congrMul (.eqRefl _) (pw_mul_bases S P K)).eqTrans
    ((show Γ ⊢[PRAAx] (pw (M*T) K*pw D J)*(pw S K*pw P K) ≐
        (pw (M*T) K*(pw D J*pw S K))*pw P K by ipra_ring).eqTrans
      (congrMul read.eqSymm (.eqRefl _)))

/-- Bound the powered argument directly using the integral
discriminant and a single observation of twice pi. -/
theorem discriminant_argument_bounds (m f b M D P T : PTm n)
    (Mlo : Γ ⊢[PRAAx] le (pw b (num 20)) M) (Mhi : Γ ⊢[PRAAx] le M (pw b (num 22)))
    (Dlo : Γ ⊢[PRAAx] le one D) (Dhi : Γ ⊢[PRAAx] le D (pw b (levelPower f)))
    (Plo : Γ ⊢[PRAAx] le T P) (Phi : Γ ⊢[PRAAx] le P (b*T)) :
    let K := scaledExponent m f
    let X := discriminantNumerator m f M D T
    let Y := discriminantDenominator m f P
    Γ ⊢[PRAAx] le (pw b (num 19*K)*Y) X ⋏ le X (pw b (num 23*K)*Y) := by
  intro K X Y
  let J := pred m
  let E := levelPower f
  have lowScale : Γ ⊢[PRAAx] pw b (num 19)*(b*T) ≐ pw b (num 20)*T :=
    (mul_assoc _ _ _).eqSymm.eqTrans (congrMul (pw_succ b (num 19)).eqSymm (.eqRefl _))
  have low : Γ ⊢[PRAAx] le (pw b (num 19)*P) (M*T) :=
    le_trans (le_congr (.eqRefl _) lowScale (mul_le_mul_left _ Phi)) (mul_le_mul_right T Mlo)
  have high : Γ ⊢[PRAAx] le (M*T) (pw b (num 22)*P) := Common.mul_le_mul Mhi Plo
  have read (j : PTm n) : Γ ⊢[PRAAx] pw (pw b j*P) K ≐ pw b (j*K)*Y :=
    (pw_mul_bases _ _ _).eqTrans (congrMul (pw_pow _ _ _) (.eqRefl _))
  have lower : Γ ⊢[PRAAx] le (pw b (num 19*K)*Y) X :=
    le_trans (le_congr (read (num 19)) (.eqRefl _) (pw_le_pw K low))
      (le_congr (Common.mul_one_right _) (.eqRefl X)
        (mul_le_mul_left (pw (M*T) K) (pw_one_le Dlo J)))
  have upperRow : Γ ⊢[PRAAx] le X ((pw b (num 22*K)*Y)*pw b K) :=
    Common.mul_le_mul (le_congr (.eqRefl _) (read (num 22)) (pw_le_pw K high))
      (le_congr (.eqRefl _) (pw_pow b E J) (pw_le_pw J Dhi))
  have upperRead : Γ ⊢[PRAAx] (pw b (num 22*K)*Y)*pw b K ≐ pw b (num 23*K)*Y :=
    (show Γ ⊢[PRAAx] (pw b (num 22*K)*Y)*pw b K ≐ (pw b (num 22*K)*pw b K)*Y by ipra_ring).eqTrans
      (congrMul ((pw_add _ _ _).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl _))) (.eqRefl _))
  exact .andI lower (le_congr (.eqRefl _) upperRead upperRow)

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
