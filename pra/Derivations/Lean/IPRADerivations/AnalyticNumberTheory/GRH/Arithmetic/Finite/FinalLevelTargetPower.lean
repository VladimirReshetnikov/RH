import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.FinalLevelLogTarget

/-! Clear the geometric-mean and half-power denominators in
the original target for the final level. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinalLevelTargetPower

open_ipra
open FinalLevelLogTarget (rank_scale_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def levelPower (f : PTm n) : PTm n := two*f

def scaledExponent (m f : PTm n) : PTm n := levelPower f*pred m

/-- Weight part of the powered numerator, times the already powered
numerator of the scaled argument. -/
def weightedNumerator (m f u b w X : PTm n) : PTm n :=
  (pw b (two*(m*u))*pw w (two*(m*monus f u)))*X

def weightedDenominator (f b Y : PTm n) : PTm n :=
  pw b (num 15*f)*Y

/-- Numerator of the original level target raised to twice the
full number of infinite places. The scaled argument is X/Y. -/
def targetPowerNumerator (m f u b w X : PTm n) : PTm n :=
  weightedNumerator m f u b w (pw X (scaledExponent m f))

def targetPowerDenominator (m f b Y : PTm n) : PTm n :=
  weightedDenominator f b (pw Y (scaledExponent m f))

/-- The original lower and upper level bounds given the already
powered scaled argument. -/
theorem weighted_power_bounds (m f u b w X Y : PTm n)
    (hm : Γ ⊢[PRAAx] le two m) (hB : Γ ⊢[PRAAx] le one b) (hW : Γ ⊢[PRAAx] le one w)
    (wCap : Γ ⊢[PRAAx] le w b) (uCap : Γ ⊢[PRAAx] le u f)
    (Xlo : Γ ⊢[PRAAx] le (pw b (num 19*scaledExponent m f)*Y) X)
    (Xhi : Γ ⊢[PRAAx] le X (pw b (num 23*scaledExponent m f)*Y)) :
    let U := weightedNumerator m f u b w X
    let V := weightedDenominator f b Y
    Γ ⊢[PRAAx] le (V*pw (pw b m) (levelPower f)) U ⋏
      le U (V*pw (pw b (num 24*m)) (levelPower f)) := by
  intro U V
  let E := levelPower f
  let K := scaledExponent m f
  let A := two*(m*u)
  let B := two*(m*monus f u)
  let C := num 15*f
  have lowExp : Γ ⊢[PRAAx] le (m*E+C) (num 19*K) := by
    have e₁ : Γ ⊢[PRAAx] (two*m+num 15)*f ≐ m*E+C := by
      dsimp only [E, C, levelPower]; ipra_ring
    have e₂ : Γ ⊢[PRAAx] (num 38*pred m)*f ≐ num 19*K := by
      dsimp only [K, scaledExponent, levelPower]; ipra_ring
    exact le_congr e₁ e₂ (mul_le_mul_right f (rank_scale_lower m hm))
  have left :
      Γ ⊢[PRAAx] V*pw (pw b m) E ≐ pw b (m*E+C)*Y := by
    refine (congrMul (.eqRefl V) (pw_pow b m E)).eqTrans ?_
    change Γ ⊢[PRAAx] (pw b C*Y)*pw b (m*E) ≐ pw b (m*E+C)*Y
    exact (show Γ ⊢[PRAAx] (pw b C*Y)*pw b (m*E) ≐ (pw b (m*E)*pw b C)*Y by ipra_ring).eqTrans
      (congrMul (pw_add b (m*E) C).eqSymm (.eqRefl _))
  have weightPos : Γ ⊢[PRAAx] le one (pw b A*pw w B) :=
    Common.one_le_mul _ _ (pw_one_le hB A) (pw_one_le hW B)
  have low : Γ ⊢[PRAAx] le (V*pw (pw b m) E) U :=
    le_trans (le_congr left.eqSymm (.eqRefl _) (mul_le_mul_right Y (pw_le_pw_exp hB lowExp)))
      (le_trans Xlo (le_congr (one_mul X) (.eqRefl U) (mul_le_mul_right X weightPos)))
  have weightExp : Γ ⊢[PRAAx] A+B ≐ m*E := by
    have join : Γ ⊢[PRAAx] A+B ≐ two*(m*(u+monus f u)) := by dsimp only [A, B]; ipra_ring
    exact join.eqTrans ((congrMul (.eqRefl _) (congrMul (.eqRefl _) (eq_add_of_le uCap).eqSymm)).eqTrans
      (by dsimp only [E, levelPower]; ipra_ring))
  have weightBound : Γ ⊢[PRAAx] le (pw b A*pw w B) (pw b (m*E)) :=
    le_congr (.eqRefl _) ((pw_add b A B).eqSymm.eqTrans (congrAp2 powF weightExp (.eqRefl _)))
      (mul_le_mul_left (pw b A) (pw_le_pw B wCap))
  have hk : Γ ⊢[PRAAx] le (pred m) m := le_of_lt (Common.pred_lt (Common.pos_of_two_le hm))
  have upperExp : Γ ⊢[PRAAx] le (m*E+num 23*K) ((num 24*m)*E) := by
    have equate : Γ ⊢[PRAAx] m*E+num 23*(E*m) ≐ (num 24*m)*E := by ipra_ring
    exact le_congr (.eqRefl _) equate
      (add_le_add_left (m*E) (mul_le_mul_left (num 23) (mul_le_mul_left E hk)))
  have midpoint : Γ ⊢[PRAAx] le U (pw b (m*E+num 23*K)*Y) := by
    have read : Γ ⊢[PRAAx] pw b (m*E)*(pw b (num 23*K)*Y) ≐ pw b (m*E+num 23*K)*Y :=
      (mul_assoc _ _ _).eqSymm.eqTrans (congrMul (pw_add _ _ _).eqSymm (.eqRefl _))
    exact le_congr (.eqRefl U) read (Common.mul_le_mul weightBound Xhi)
  have highRead : Γ ⊢[PRAAx] pw b C*(pw b ((num 24*m)*E)*Y) ≐ V*pw (pw b (num 24*m)) E := by
    refine (show Γ ⊢[PRAAx] pw b C*(pw b ((num 24*m)*E)*Y) ≐ (pw b C*Y)*pw b ((num 24*m)*E) by ipra_ring).eqTrans ?_
    exact congrMul (.eqRefl V) (pw_pow _ _ _).eqSymm
  have high : Γ ⊢[PRAAx] le U (V*pw (pw b (num 24*m)) E) :=
    le_trans (le_trans midpoint (mul_le_mul_right Y (pw_le_pw_exp hB upperExp)))
      (le_congr (one_mul _) highRead (mul_le_mul_right _ (pw_one_le hB C)))
  exact .andI low high

/-- The same bounds when the scaled argument is supplied before
raising it to the clearing exponent. -/
theorem target_power_bounds (m f u b w X Y : PTm n)
    (hm : Γ ⊢[PRAAx] le two m) (hB : Γ ⊢[PRAAx] le one b) (hW : Γ ⊢[PRAAx] le one w)
    (wCap : Γ ⊢[PRAAx] le w b) (uCap : Γ ⊢[PRAAx] le u f)
    (Xlo : Γ ⊢[PRAAx] le (pw b (num 19)*Y) X)
    (Xhi : Γ ⊢[PRAAx] le X (pw b (num 23)*Y)) :
    let U := targetPowerNumerator m f u b w X
    let V := targetPowerDenominator m f b Y
    Γ ⊢[PRAAx] le (V*pw (pw b m) (levelPower f)) U ⋏
      le U (V*pw (pw b (num 24*m)) (levelPower f)) := by
  let K := scaledExponent m f
  have read (j : PTm n) : Γ ⊢[PRAAx] pw (pw b j*Y) K ≐ pw b (j*K)*pw Y K :=
    (pw_mul_bases _ _ _).eqTrans (congrMul (pw_pow _ _ _) (.eqRefl _))
  exact weighted_power_bounds m f u b w (pw X K) (pw Y K) hm hB hW wCap uCap
    (le_congr (read (num 19)) (.eqRefl _) (pw_le_pw K Xlo))
    (le_congr (.eqRefl _) (read (num 23)) (pw_le_pw K Xhi))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinalLevelTargetPower
