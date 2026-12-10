import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.FinalLevelTargetPower
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.FinalLevelCofinalLog
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.FinalLevelPiBracket
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.FinalLevelPowerWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.FinalLevelScaledArgument

/-! Use the same computed cofinal data to form the powered target,
round its integer window, and select the final prime. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinalLevelCofinalPower

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (blog le_of_pw_two_lt_succ lt_blog_all)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelCofinalLog (cofinal_weight_guards)
open FinalLevelPlaceCount (fullCount)
open FinalLevelPowerWindow (final_level_for_power transfer_rounded_bounds upper)
open FinalLevelRationalCutoff (roundUp)
open FinalLevelScaledArgument (cofinal_argument_bounds)
open FinalLevelTargetPower (levelPower scaledExponent targetPowerNumerator targetPowerDenominator
  target_power_bounds weightedDenominator weightedNumerator weighted_power_bounds)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleMultiple (baseExponent cutoffExponent weightBase weight_base_window)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixedPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase cofinal_cutoff_bounds cutoffWithPrincipal farCutoff windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open PrincipalLevelComputedNorm (normData principalProduct principal_product_bounds)
open PrincipalLevelModulus (progressionModulus)
open PrincipalLevelPrimeWindowScan (intervalAvailable intervalRow selectInterval)
open PrincipalLevelSplitRoot (betaReal betaImag)

private theorem width_reserve {n : ℕ} {Θ : List (Fm PTm n)} (W q N : PTm n)
    (hW : Θ ⊢[PRAAx] le two W) (hq : Θ ⊢[PRAAx] le one q)
    (qLe : Θ ⊢[PRAAx] le q N) (far : Θ ⊢[PRAAx] le (pw two W) N) :
    Θ ⊢[PRAAx] le (pw two (pw (W+two) two)) (weightBase q N) :=
  le_trans (pw_le_pw_exp Common.one_le_two
    (le_trans (le_congr (.eqRefl _) ((pw_mul_bases _ _ _).eqTrans (congrMul (pw_numeral 2 2) (.eqRefl _)))
      (pw_le_pw two (le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left W hW))))
      (mul_le_mul_left (num 4) (le_trans (pw_le_pw two
        (le_trans (le_of_pw_two_lt_succ (lt_of_le_of_lt far (lt_blog_all N))) (le_succ_self (blog N))))
        (pw_le_pw_exp (Common.one_le_succ (blog N)) (le_of_eq_add (d := num 4) (by ipra_ring)))))))
    (weight_base_window q N hq (le_trans hq qLe) qLe).andE₂.andE₁

variable {Γ : List (Fm PTm 1)}

/-- The original cofinal weight base pays the square of the window
width with two extra binary steps for rounding. -/
theorem cofinal_width_reserve (s : Inputs) (x t : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    Γ ⊢[PRAAx] le (pw two (pw (windowWidth s x t+two) two)) (cofinalBase s x t) := by
  have cuts := cofinal_cutoff_bounds s x t srcF srcG large
  exact width_reserve (windowWidth s x t) (conductor s.leftModulus x) (farCutoff s x t)
    (le_trans (le_trans (le_of_eq_add (d := num 62499) (by ipra_ring)) cuts.andE₁) (le_base_pw Common.one_le_two))
    cuts.andE₂.andE₁ cuts.andE₂.andE₂.andE₁ cuts.andE₂.andE₂.andE₂.andE₁

def numerator (s : Inputs) (x t R T : PTm 1) : PTm 1 :=
  let b := cofinalBase s x t
  let W := windowWidth s x t
  let Q := progressionModulus s.leftModulus s.twist x
  let M := principalProduct s.twist Q b W
  targetPowerNumerator (nearRank x) (fullCount s.leftModulus x) (length (fixedPlaces s x t))
    b (offWeight x (farCutoff s x t) b) (M*R*T)

def denominator (s : Inputs) (x t S P : PTm 1) : PTm 1 :=
  targetPowerDenominator (nearRank x) (fullCount s.leftModulus x) (cofinalBase s x t) (S*P)

/-- Given rational observations R/S and P/T of the scaled field
constants with the source size bounds, use the actual principal
product and both cofinal weights to choose the rounded window. -/
theorem final_level_at_cofinal_power (s : Inputs) (x t R S P T : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (hS : Γ ⊢[PRAAx] le one S) (hT : Γ ⊢[PRAAx] le one T)
    (Rlo : Γ ⊢[PRAAx] le S R) (Rhi : Γ ⊢[PRAAx] le R (cofinalBase s x t*S))
    (Plo : Γ ⊢[PRAAx] le T P) (Phi : Γ ⊢[PRAAx] le P (cofinalBase s x t*T))
    (pair : Γ ⊢[PRAAx] normData s.twist (progressionModulus s.leftModulus s.twist x)
      (cofinalBase s x t) (windowWidth s x t))
    (supply : let U := numerator s x t R T
      let V := denominator s x t S P
      let E := levelPower (fullCount s.leftModulus x)
      let W := windowWidth s x t
      Γ ⊢[PRAAx] intervalAvailable (progressionModulus s.leftModulus s.twist x) (roundUp U V E) (upper U V E W)) :
    let U := numerator s x t R T
    let V := denominator s x t S P
    let E := levelPower (fullCount s.leftModulus x)
    let W := windowWidth s x t
    let Q := progressionModulus s.leftModulus s.twist x
    let p := selectInterval Q (roundUp U V E) (upper U V E W)
    Γ ⊢[PRAAx] intervalRow p Q (roundUp U V E) (upper U V E W) ⋏
      (betaReal p*betaReal p+betaImag p*betaImag p ≐ p) ⋏
      le U (V*pw p E) ⋏ le (V*pw p E) (U*pw (pw two (succ W)) E) := by
  intro U V E W Q p
  let b := cofinalBase s x t
  let m := nearRank x
  let f := fullCount s.leftModulus x
  let M := principalProduct s.twist Q b W
  let w := offWeight x (farCutoff s x t) b
  have guards := cofinal_weight_guards s x t one srcF srcG large orig
  have weights := guards.andE₂.andE₂.andE₂.andE₂
  have hB := le_trans weights.andE₂.andE₁ weights.andE₂.andE₂
  have hV : Γ ⊢[PRAAx] le one V :=
    Common.one_le_mul _ _ (pw_one_le hB (num 15*f))
      (pw_one_le (Common.one_le_mul S P hS (le_trans hT Plo)) (scaledExponent m f))
  have args := cofinal_argument_bounds s x t R S P T pair Rlo Rhi Plo Phi
  have hU : Γ ⊢[PRAAx] le V U := le_trans (le_congr (Common.mul_one_right V) (.eqRefl _)
    (mul_le_mul_left V (pw_one_le (pw_one_le hB m) E)))
    (target_power_bounds m f (length (fixedPlaces s x t)) b w (M*R*T) (S*P)
      guards.andE₁ hB weights.andE₂.andE₁ weights.andE₂.andE₂ weights.andE₁ args.andE₁ args.andE₂).andE₁
  exact final_level_for_power s.leftModulus s.twist x U V E W srcF.andE₁
    (le_trans Common.one_le_two srcF.andE₂.andE₁.andE₁) orig hV hU
    (Common.one_le_mul two f Common.one_le_two guards.andE₂.andE₁) supply

/-- Powered final-level numerator using the absolute field discriminant
`D` and `P/T` as the rational observation of twice pi. -/
def integralNumerator (s : Inputs) (x t D T : PTm 1) : PTm 1 :=
  let b := cofinalBase s x t
  let m := nearRank x
  let f := fullCount s.leftModulus x
  let M := principalProduct s.twist (progressionModulus s.leftModulus s.twist x) b (windowWidth s x t)
  weightedNumerator m f (length (fixedPlaces s x t)) b (offWeight x (farCutoff s x t) b)
    (FinalLevelScaledArgument.discriminantNumerator m f M D T)

def integralDenominator (s : Inputs) (x t P : PTm 1) : PTm 1 :=
  weightedDenominator (fullCount s.leftModulus x) (cofinalBase s x t)
    (FinalLevelScaledArgument.discriminantDenominator (nearRank x) (fullCount s.leftModulus x) P)

/-- Align the factors common to two observations at the same scale.
All the observation dependence is in the powered cross-product. -/
private theorem integral_cross (s : Inputs) (x t D P T : PTm 1) :
    let m := nearRank x
    let f := fullCount s.leftModulus x
    let K := scaledExponent m f
    let b := cofinalBase s x t
    let C := integralNumerator s x t D one*pw b (num 15*f)
    Γ ⊢[PRAAx] integralNumerator s x t D T*integralDenominator s x t P ≐ C*pw (T*P) K := by
  intro m f K b C
  let M := principalProduct s.twist (progressionModulus s.leftModulus s.twist x) b (windowWidth s x t)
  let A := pw b (two*(m*length (fixedPlaces s x t)))*pw (offWeight x (farCutoff s x t) b) (two*(m*monus f (length (fixedPlaces s x t))))
  let L := pw D (pred m)
  refine (congrMul (congrMul (.eqRefl A) (congrMul (pw_mul_bases M T K) (.eqRefl L))) (.eqRefl _)).eqTrans ?_
  refine (show Γ ⊢[PRAAx] (A*((pw M K*pw T K)*L))*(pw b (num 15*f)*pw P K) ≐
    (A*(pw M K*L)*pw b (num 15*f))*(pw T K*pw P K) by ipra_ring).eqTrans ?_
  exact congrMul (congrMul (congrMul (.eqRefl A) (congrMul (congrAp2 powF (.eqRefl K) (Common.mul_one_right M)) (.eqRefl L))).eqSymm (.eqRefl _))
    (pw_mul_bases T P K).eqSymm

/-- Pay the effect of moving from one rational observation of twice π
to a larger one within the powered factor-two allowance. -/
theorem integral_level_bounds_of_observation (s : Inputs) (x t D P T R S p : PTm 1)
    (hV : Γ ⊢[PRAAx] le one (integralDenominator s x t P))
    (hE : Γ ⊢[PRAAx] le one (levelPower (fullCount s.leftModulus x)))
    (observed : let K := scaledExponent (nearRank x) (fullCount s.leftModulus x)
      Γ ⊢[PRAAx] le (pw (P*S) K) (pw (T*R) K) ⋏ le (pw (T*R) K) (two*pw (P*S) K))
    (range : let U := integralNumerator s x t D T
      let V := integralDenominator s x t P
      let E := levelPower (fullCount s.leftModulus x)
      let W := windowWidth s x t
      Γ ⊢[PRAAx] le U (V*pw p E) ⋏ le (V*pw p E) (U*pw (pw two (succ W)) E)) :
    let A := integralNumerator s x t D S
    let B := integralDenominator s x t R
    let E := levelPower (fullCount s.leftModulus x)
    let W := windowWidth s x t
    Γ ⊢[PRAAx] le A (B*pw p E) ⋏ le (B*pw p E) (A*pw (pw two (succ (succ W))) E) := by
  intro A B E W
  let K := scaledExponent (nearRank x) (fullCount s.leftModulus x)
  let C := integralNumerator s x t D one*pw (cofinalBase s x t) (num 15*fullCount s.leftModulus x)
  have av : Γ ⊢[PRAAx] A*integralDenominator s x t P ≐ C*pw (P*S) K :=
    (integral_cross s x t D P S).eqTrans (congrMul (.eqRefl C) (congrAp2 powF (.eqRefl _) (mul_comm S P)))
  have hi : Γ ⊢[PRAAx] C*(two*pw (P*S) K) ≐ two*A*integralDenominator s x t P :=
    (show Γ ⊢[PRAAx] C*(two*pw (P*S) K) ≐ two*(C*pw (P*S) K) by ipra_ring).eqTrans
      ((congrMul (.eqRefl two) av.eqSymm).eqTrans (mul_assoc _ _ _).eqSymm)
  exact transfer_rounded_bounds (integralNumerator s x t D T) (integralDenominator s x t P) A B E W p hV hE
    (.andI (le_congr av.eqSymm (integral_cross s x t D R T).eqSymm (mul_le_mul_left C observed.andE₁))
      (le_congr (integral_cross s x t D R T).eqSymm hi (mul_le_mul_left C observed.andE₂))) range

/-- Use the absolute field discriminant and the principal product in the
power calculation. The discriminant bound is at the original field conductor. -/
theorem final_level_at_integral_discriminant (s : Inputs) (x t D P T : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (hT : Γ ⊢[PRAAx] le one T)
    (Dlo : Γ ⊢[PRAAx] le one D)
    (Dhi : Γ ⊢[PRAAx] le D (pw (conductor s.leftModulus x*s.twist) (levelPower (fullCount s.leftModulus x))))
    (Plo : Γ ⊢[PRAAx] le T P) (Phi : Γ ⊢[PRAAx] le P (cofinalBase s x t*T))
    (pair : Γ ⊢[PRAAx] normData s.twist (progressionModulus s.leftModulus s.twist x)
      (cofinalBase s x t) (windowWidth s x t))
    (supply : let U := integralNumerator s x t D T
      let V := integralDenominator s x t P
      let E := levelPower (fullCount s.leftModulus x)
      let W := windowWidth s x t
      Γ ⊢[PRAAx] intervalAvailable (progressionModulus s.leftModulus s.twist x) (roundUp U V E) (upper U V E W)) :
    let U := integralNumerator s x t D T
    let V := integralDenominator s x t P
    let E := levelPower (fullCount s.leftModulus x)
    let W := windowWidth s x t
    let Q := progressionModulus s.leftModulus s.twist x
    let p := selectInterval Q (roundUp U V E) (upper U V E W)
    Γ ⊢[PRAAx] intervalRow p Q (roundUp U V E) (upper U V E W) ⋏
      (betaReal p*betaReal p+betaImag p*betaImag p ≐ p) ⋏
      le U (V*pw p E) ⋏ le (V*pw p E) (U*pw (pw two (succ W)) E) := by
  intro U V E W Q p
  let b := cofinalBase s x t
  let m := nearRank x
  let f := fullCount s.leftModulus x
  have guards := cofinal_weight_guards s x t one srcF srcG large orig
  have weights := guards.andE₂.andE₂.andE₂.andE₂
  have hB := le_trans weights.andE₂.andE₁ weights.andE₂.andE₂
  have hV : Γ ⊢[PRAAx] le one V :=
    Common.one_le_mul _ _ (pw_one_le hB (num 15*f)) (pw_one_le (le_trans hT Plo) (scaledExponent m f))
  have hE := Common.one_le_mul two f Common.one_le_two guards.andE₂.andE₁
  have product := principal_product_bounds _ _ _ _ pair
  have args := FinalLevelScaledArgument.discriminant_argument_bounds m f b
    (principalProduct s.twist Q b W) D P T product.andE₁ product.andE₂ Dlo
    (le_trans Dhi (pw_le_pw E guards.andE₂.andE₂.andE₁)) Plo Phi
  have hU : Γ ⊢[PRAAx] le V U := le_trans (le_congr (one_mul V) (.eqRefl _)
    (mul_le_mul_right V (pw_one_le (pw_one_le hB m) E)))
    (le_congr (mul_comm _ _) (.eqRefl _) (weighted_power_bounds m f (length (fixedPlaces s x t))
      b (offWeight x (farCutoff s x t) b) _ _ guards.andE₁ hB weights.andE₂.andE₁ weights.andE₂.andE₂
      weights.andE₁ args.andE₁ args.andE₂).andE₁)
  exact final_level_for_power s.leftModulus s.twist x U V E W srcF.andE₁
    (le_trans Common.one_le_two srcF.andE₂.andE₁.andE₁) orig hV hU hE supply

def piPrecision (s : Inputs) (x : PTm 1) : PTm 1 :=
  FinalLevelPiBracket.precision (scaledExponent (nearRank x) (fullCount s.leftModulus x))

/-- The conclusion formula of `final_level_at_pi_bracket` and its downstream specializations. -/
abbrev piBracketConclusion (s : Inputs) (x t D j : PTm 1) : Fm PTm 1 :=
  let k := piPrecision s x
  let U := integralNumerator s x t D (FinalLevelPiBracket.denominator k)
  let V := integralDenominator s x t (FinalLevelPiBracket.numerator k)
  let E := levelPower (fullCount s.leftModulus x)
  let W := windowWidth s x t
  let Q := progressionModulus s.leftModulus s.twist x
  let p := selectInterval Q (roundUp U V E) (upper U V E W)
  let A := integralNumerator s x t D (FinalLevelPiBracket.piDen j)
  let B := integralDenominator s x t (two*FinalLevelPiBracket.piNum j)
  intervalRow p Q (roundUp U V E) (upper U V E W) ⋏
    (betaReal p*betaReal p+betaImag p*betaImag p ≐ p) ⋏
    le A (B*pw p E) ⋏ le (B*pw p E) (A*pw (pw two (succ (succ W))) E)

/-- Select the final prime using the computed lower observation of
twice π. The same prime meets the powered target at every later
arctangent grid, and the extra error costs at most one binary step. -/
theorem final_level_at_pi_bracket (s : Inputs) (x t D j : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (Dlo : Γ ⊢[PRAAx] le one D)
    (Dhi : Γ ⊢[PRAAx] le D (pw (conductor s.leftModulus x*s.twist) (levelPower (fullCount s.leftModulus x))))
    (pair : Γ ⊢[PRAAx] normData s.twist (progressionModulus s.leftModulus s.twist x)
      (cofinalBase s x t) (windowWidth s x t))
    (later : Γ ⊢[PRAAx] le (piPrecision s x) j)
    (supply : let k := piPrecision s x
      let U := integralNumerator s x t D (FinalLevelPiBracket.denominator k)
      let V := integralDenominator s x t (FinalLevelPiBracket.numerator k)
      let E := levelPower (fullCount s.leftModulus x)
      let W := windowWidth s x t
      Γ ⊢[PRAAx] intervalAvailable (progressionModulus s.leftModulus s.twist x) (roundUp U V E) (upper U V E W)) :
    Γ ⊢[PRAAx] piBracketConclusion s x t D j := by
  let k := piPrecision s x
  let U := integralNumerator s x t D (FinalLevelPiBracket.denominator k)
  let V := integralDenominator s x t (FinalLevelPiBracket.numerator k)
  let E := levelPower (fullCount s.leftModulus x)
  let W := windowWidth s x t
  let Q := progressionModulus s.leftModulus s.twist x
  let p := selectInterval Q (roundUp U V E) (upper U V E W)
  let f := fullCount s.leftModulus x
  let K := scaledExponent (nearRank x) f
  let P := FinalLevelPiBracket.numerator k
  let T := FinalLevelPiBracket.denominator k
  have sizes := FinalLevelPiBracket.size_bounds k (FinalLevelPiBracket.precision_positive (Γ := Γ) K)
  have bEight : Γ ⊢[PRAAx] le (num 8) (cofinalBase s x t) :=
    le_trans (le_congr (pw_numeral 2 3) (.eqRefl _) (pw_le_pw_exp Common.one_le_two
      (le_trans (le_congr (.eqRefl _) (pw_numeral 2 2).eqSymm (le_succ_self (num 3))) (pw_le_pw two (le_add_left two W)))))
      (cofinal_width_reserve s x t srcF srcG (le_trans (le_add_right _ _) large))
  have Plo : Γ ⊢[PRAAx] le T P := le_trans
    (le_congr (one_mul T) (.eqRefl _) (mul_le_mul_right T Common.one_le_two)) sizes.andE₂.andE₁
  have chosen := final_level_at_integral_discriminant s x t D P T srcF srcG large orig
    sizes.andE₁ Dlo Dhi Plo (le_trans sizes.andE₂.andE₂ (mul_le_mul_right T bEight)) pair supply
  have hV : Γ ⊢[PRAAx] le one V := Common.one_le_mul _ _
    (pw_one_le (le_trans (Common.one_le_succ (num 7)) bEight) (num 15*f)) (pw_one_le (le_trans sizes.andE₁ Plo) K)
  have hE : Γ ⊢[PRAAx] le one E := Common.one_le_mul _ _ Common.one_le_two
    (cofinal_weight_guards s x t one srcF srcG large orig).andE₂.andE₁
  exact .andI chosen.andE₁ (.andI chosen.andE₂.andE₁
    (integral_level_bounds_of_observation s x t D P T (two*FinalLevelPiBracket.piNum j)
      (FinalLevelPiBracket.piDen j) p hV hE (FinalLevelPiBracket.later_power_bounds K j later)
      chosen.andE₂.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinalLevelCofinalPower
