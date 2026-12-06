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
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelCofinalLog (cofinal_weight_guards)
open FinalLevelPlaceCount (fullCount)
open FinalLevelPowerWindow (final_level_for_power upper)
open FinalLevelRationalCutoff (roundUp)
open FinalLevelScaledArgument (cofinal_argument_bounds)
open FinalLevelTargetPower (levelPower scaledExponent targetPowerNumerator targetPowerDenominator target_power_bounds)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (fixedPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase cutoffWithPrincipal farCutoff windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open PrincipalLevelComputedNorm (normData principalProduct)
open PrincipalLevelModulus (progressionModulus)
open PrincipalLevelPrimeWindowScan (intervalAvailable intervalRow selectInterval)
open PrincipalLevelSplitRoot (betaReal betaImag)

variable {Γ : List (Fm PTm 1)}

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

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinalLevelCofinalPower
