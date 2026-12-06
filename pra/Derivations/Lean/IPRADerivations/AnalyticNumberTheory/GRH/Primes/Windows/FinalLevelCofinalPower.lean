import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.FinalLevelTargetPower
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.FinalLevelCofinalLog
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
open FinalLevelPowerWindow (final_level_for_power upper)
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
    Θ ⊢[PRAAx] le (pw two (pw (W+two) two)) (weightBase q N) := by
  let j := cutoffExponent N
  have Wle : Θ ⊢[PRAAx] le W j :=
    le_trans (le_of_pw_two_lt_succ (lt_of_le_of_lt far (lt_blog_all N))) (le_succ_self (blog N))
  have double : Θ ⊢[PRAAx] le (W+two) (two*W) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left W hW)
  have square : Θ ⊢[PRAAx] le (pw (W+two) two) (num 4*pw W two) :=
    le_congr (.eqRefl _) ((pw_mul_bases _ _ _).eqTrans (congrMul (pw_numeral 2 2) (.eqRefl _)))
      (pw_le_pw two double)
  have twoLeSix : Θ ⊢[PRAAx] le two (num 6) := le_of_eq_add (d := num 4) (by ipra_ring)
  have power : Θ ⊢[PRAAx] le (pw W two) (pw j (num 6)) :=
    le_trans (pw_le_pw two Wle) (pw_le_pw_exp (Common.one_le_succ (blog N)) twoLeSix)
  have room : Θ ⊢[PRAAx] le (pw (W+two) two) (baseExponent N) :=
    le_trans square (mul_le_mul_left (num 4) power)
  exact le_trans (pw_le_pw_exp Common.one_le_two room)
    (weight_base_window q N hq (le_trans hq qLe) qLe).andE₂.andE₁

variable {Γ : List (Fm PTm 1)}

/-- The original cofinal weight base pays the square of the window
width with two extra binary steps for rounding. -/
theorem cofinal_width_reserve (s : Inputs) (x t : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    Γ ⊢[PRAAx] le (pw two (pw (windowWidth s x t+two) two)) (cofinalBase s x t) := by
  let a := (atNear s x t).geometry.scale
  have cuts := cofinal_cutoff_bounds s x t srcF srcG large
  have aTwo : Γ ⊢[PRAAx] le two a :=
    le_trans (le_of_eq_add (d := num 62499) (by ipra_ring)) cuts.andE₁
  have width : Γ ⊢[PRAAx] le two (windowWidth s x t) :=
    le_trans aTwo (le_base_pw Common.one_le_two)
  exact width_reserve (windowWidth s x t) (conductor s.leftModulus x) (farCutoff s x t)
    width cuts.andE₂.andE₁ cuts.andE₂.andE₂.andE₁ cuts.andE₂.andE₂.andE₂.andE₁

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
  have hm := guards.andE₁
  have hf := guards.andE₂.andE₁
  have weights := guards.andE₂.andE₂.andE₂.andE₂
  have wLo := weights.andE₂.andE₁
  have wHi := weights.andE₂.andE₂
  have hB := le_trans wLo wHi
  have hV : Γ ⊢[PRAAx] le one V :=
    Common.one_le_mul _ _ (pw_one_le hB (num 15*f))
      (pw_one_le (Common.one_le_mul S P hS (le_trans hT Plo)) (scaledExponent m f))
  have hE := Common.one_le_mul two f Common.one_le_two hf
  have args := cofinal_argument_bounds s x t R S P T pair Rlo Rhi Plo Phi
  have powers := target_power_bounds m f (length (fixedPlaces s x t)) b w (M*R*T) (S*P)
    hm hB wLo wHi weights.andE₁ args.andE₁ args.andE₂
  have hU : Γ ⊢[PRAAx] le V U := le_trans (le_congr (Common.mul_one_right V) (.eqRefl _)
    (mul_le_mul_left V (pw_one_le (pw_one_le hB m) E))) powers.andE₁
  have hd := le_trans Common.one_le_two srcF.andE₂.andE₁.andE₁
  exact final_level_for_power s.leftModulus s.twist x U V E W srcF.andE₁ hd orig hV hU hE supply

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
  let M := principalProduct s.twist Q b W
  let w := offWeight x (farCutoff s x t) b
  have guards := cofinal_weight_guards s x t one srcF srcG large orig
  have weights := guards.andE₂.andE₂.andE₂.andE₂
  have hB := le_trans weights.andE₂.andE₁ weights.andE₂.andE₂
  have hV : Γ ⊢[PRAAx] le one V :=
    Common.one_le_mul _ _ (pw_one_le hB (num 15*f)) (pw_one_le (le_trans hT Plo) (scaledExponent m f))
  have hE := Common.one_le_mul two f Common.one_le_two guards.andE₂.andE₁
  have product := principal_product_bounds _ _ _ _ pair
  have dLeBase : Γ ⊢[PRAAx] le D (pw b E) := le_trans Dhi (pw_le_pw E guards.andE₂.andE₂.andE₁)
  have args := FinalLevelScaledArgument.discriminant_argument_bounds m f b M D P T
    product.andE₁ product.andE₂ Dlo dLeBase Plo Phi
  have powers := weighted_power_bounds m f (length (fixedPlaces s x t)) b w _ _
    guards.andE₁ hB weights.andE₂.andE₁ weights.andE₂.andE₂ weights.andE₁ args.andE₁ args.andE₂
  have hU : Γ ⊢[PRAAx] le V U := le_trans (le_congr (one_mul V) (.eqRefl _)
    (mul_le_mul_right V (pw_one_le (pw_one_le hB m) E)))
    (le_congr (mul_comm _ _) (.eqRefl _) powers.andE₁)
  have hd := le_trans Common.one_le_two srcF.andE₂.andE₁.andE₁
  exact final_level_for_power s.leftModulus s.twist x U V E W srcF.andE₁ hd orig hV hU hE supply

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinalLevelCofinalPower
