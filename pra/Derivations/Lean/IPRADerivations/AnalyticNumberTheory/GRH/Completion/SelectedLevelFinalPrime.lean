import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SelectedLevelCofinalSupply

/-!
# The final principal level without prime-supply hypotheses

Notation: `q = s.leftModulus`, `d = s.twist`, `b = cofinalBase s x t`, `W = windowWidth s x t`,
`m = nearRank x`, `f = fullCount q x`, `E = levelPower f = 2·f`,
`Q = progressionModulus q d x`.

The three theorems `final_level_at_cofinal_power`, `final_level_at_integral_discriminant` and
`final_level_at_pi_bracket` of `FinalLevelCofinalPower` select the first prime `p ≡ 1 (mod Q)` of
the rounded interval `[roundUp U V E, roundUp U V E · 2^W]` of a powered target `U/V`, compute
its two-square norm and bound `p^E` against the target. Each has two prime-distribution
hypotheses: `pair`, the principal norm data `normData d Q b W`, and `supply`, the existence of a
prime of the class in the rounded interval. This module removes both.

* `pair` is `PrimeWindowTowerFinalSupply.principal_norm_above_cutoff`.
* `supply` is `SelectedLevelCofinalSupply.supply_of_power_bounds`: each target satisfies
  `V · (b^m)^E ≤ U ≤ V · (b^(24·m))^E` (`integral_power_bounds`, `cofinal_power_bounds`, the
  bounds the original proofs derive internally), so the rounded root lies in
  `[b^m, 2·b^(24·m)] ⊆ [2^W, 2^(W^A)]` with `A = towerExponent s t`, and the rounded interval is
  one of the dyadic windows of the fixed-base tower statement.

Main theorems, each with the conclusion of the corresponding `final_level_at_*` theorem verbatim:

* `selected_level_at_pi_bracket` (the strongest): the target uses the computed lower observation
  of `2π` at the precision `piPrecision s x`; the selected prime meets the powered target at every
  later arctangent grid `j`.
* `selected_level_at_integral_discriminant`: the target uses one rational observation `P/T` of
  `2π`.
* `selected_level_at_cofinal_power`: the target uses rational observations `R/S` of the root
  discriminant and `P/T` of `2π`.

The single cutoff floor is `cutoffWithSupply supplyThreshold s t`, the floor of
`principal_norm_above_cutoff`. It is not enlarged: the tower statement is used at the same base
`q·d`, level and exponent `A` for both prime supplies.

Hypotheses that remain (none is a prime-distribution statement):

* the two `source` guards, `18480 ∣ q` (which contains `16 ∣ q`) and `q ∣ 2·(d+1)`;
* the cutoff floor `cutoffWithSupply supplyThreshold s t ≤ x`;
* `Dlo : 1 ≤ D` and `Dhi : D ≤ (conductor q x · d)^E`, the size of the absolute field
  discriminant `D`. Nothing in this module produces `D`; the conditional source of these two
  bounds is `FinalLevelDifferentNorm.discriminant_of_cofactor_remainder`;
* in `selected_level_at_pi_bracket`, the grid index `piPrecision s x ≤ j`;
* in the other two theorems, the size bounds on the rational observations in their signatures.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SelectedLevelFinalPrime

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' dvd_trans')
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelCofinalLog (cofinal_weight_guards)
open FinalLevelCofinalPower (cofinal_width_reserve final_level_at_cofinal_power
  final_level_at_integral_discriminant final_level_at_pi_bracket integralDenominator
  integralNumerator piPrecision)
open FinalLevelPlaceCount (fullCount)
open FinalLevelPowerWindow (upper)
open FinalLevelRationalCutoff (roundUp)
open FinalLevelScaledArgument (cofinal_argument_bounds)
open FinalLevelTargetPower (levelPower scaledExponent target_power_bounds weighted_power_bounds)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (fixedPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase cutoffWithPrincipal farCutoff windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open PrincipalLevelComputedNorm (normData principalProduct principal_product_bounds)
open PrincipalLevelModulus (progressionModulus)
open PrincipalLevelPrimeWindowScan (intervalAvailable intervalRow selectInterval)
open PrincipalLevelSplitRoot (betaReal betaImag)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open PrimeWindowTowerFinalSupply (principal_norm_above_cutoff)
open SelectedLevelCofinalSupply (supply_of_power_bounds)

variable {Γ : List (Fm PTm 1)}

/-- The divisibility by sixteen is part of the divisibility by `18480 = 16 · 1155`. -/
theorem sixteen_of_orig (q : PTm 1) (orig : Γ ⊢[PRAAx] dvd (num 18480) q) :
    Γ ⊢[PRAAx] dvd (num 16) q := by
  have h16 : Γ ⊢[PRAAx] num 16 ≐ succ (pred (num 16)) := Common.succ_pos (num 15)
  have basePos : Γ ⊢[PRAAx] num 18480 ≐ succ (pred (num 18480)) := Common.succ_pos (num 18479)
  exact dvd_trans' h16 basePos
    (dvd_of_eq' h16 (show Γ ⊢[PRAAx] num 18480 ≐ num 16*num 1155 by ipra_ring)) orig

/-! ### The power bounds of the targets -/

/-- The powered target built from the integral discriminant lies between the `E`-th powers of
`b^m` and `b^(24·m)`. -/
theorem integral_power_bounds (s : Inputs) (x t D P T : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (hT : Γ ⊢[PRAAx] le one T)
    (Dlo : Γ ⊢[PRAAx] le one D)
    (Dhi : Γ ⊢[PRAAx] le D (pw (conductor s.leftModulus x*s.twist)
      (levelPower (fullCount s.leftModulus x))))
    (Plo : Γ ⊢[PRAAx] le T P) (Phi : Γ ⊢[PRAAx] le P (cofinalBase s x t*T))
    (pair : Γ ⊢[PRAAx] normData s.twist (progressionModulus s.leftModulus s.twist x)
      (cofinalBase s x t) (windowWidth s x t)) :
    let U := integralNumerator s x t D T
    let V := integralDenominator s x t P
    let E := levelPower (fullCount s.leftModulus x)
    let b := cofinalBase s x t
    let m := nearRank x
    Γ ⊢[PRAAx] le one V ⋏ le one E ⋏ le (V*pw (pw b m) E) U ⋏
      le U (V*pw (pw b (num 24*m)) E) := by
  intro U V E b m
  let f := fullCount s.leftModulus x
  let Q := progressionModulus s.leftModulus s.twist x
  let M := principalProduct s.twist Q b (windowWidth s x t)
  let w := offWeight x (farCutoff s x t) b
  have guards := cofinal_weight_guards s x t one srcF srcG large orig
  have weights := guards.andE₂.andE₂.andE₂.andE₂
  have hB := le_trans weights.andE₂.andE₁ weights.andE₂.andE₂
  have hV : Γ ⊢[PRAAx] le one V :=
    Common.one_le_mul _ _ (pw_one_le hB (num 15*f))
      (pw_one_le (le_trans hT Plo) (scaledExponent m f))
  have hE : Γ ⊢[PRAAx] le one E := Common.one_le_mul two f Common.one_le_two guards.andE₂.andE₁
  have product := principal_product_bounds _ _ _ _ pair
  have dLeBase : Γ ⊢[PRAAx] le D (pw b E) := le_trans Dhi (pw_le_pw E guards.andE₂.andE₂.andE₁)
  have args := FinalLevelScaledArgument.discriminant_argument_bounds m f b M D P T
    product.andE₁ product.andE₂ Dlo dLeBase Plo Phi
  have powers := weighted_power_bounds m f (length (fixedPlaces s x t)) b w _ _
    guards.andE₁ hB weights.andE₂.andE₁ weights.andE₂.andE₂ weights.andE₁ args.andE₁ args.andE₂
  exact .andI hV (.andI hE powers)

/-- The powered target built from two rational observations lies between the `E`-th powers of
`b^m` and `b^(24·m)`. -/
theorem cofinal_power_bounds (s : Inputs) (x t R S P T : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (hS : Γ ⊢[PRAAx] le one S) (hT : Γ ⊢[PRAAx] le one T)
    (Rlo : Γ ⊢[PRAAx] le S R) (Rhi : Γ ⊢[PRAAx] le R (cofinalBase s x t*S))
    (Plo : Γ ⊢[PRAAx] le T P) (Phi : Γ ⊢[PRAAx] le P (cofinalBase s x t*T))
    (pair : Γ ⊢[PRAAx] normData s.twist (progressionModulus s.leftModulus s.twist x)
      (cofinalBase s x t) (windowWidth s x t)) :
    let U := FinalLevelCofinalPower.numerator s x t R T
    let V := FinalLevelCofinalPower.denominator s x t S P
    let E := levelPower (fullCount s.leftModulus x)
    let b := cofinalBase s x t
    let m := nearRank x
    Γ ⊢[PRAAx] le one V ⋏ le one E ⋏ le (V*pw (pw b m) E) U ⋏
      le U (V*pw (pw b (num 24*m)) E) := by
  intro U V E b m
  let f := fullCount s.leftModulus x
  let Q := progressionModulus s.leftModulus s.twist x
  let M := principalProduct s.twist Q b (windowWidth s x t)
  let w := offWeight x (farCutoff s x t) b
  have guards := cofinal_weight_guards s x t one srcF srcG large orig
  have weights := guards.andE₂.andE₂.andE₂.andE₂
  have wLo := weights.andE₂.andE₁
  have wHi := weights.andE₂.andE₂
  have hB := le_trans wLo wHi
  have hV : Γ ⊢[PRAAx] le one V :=
    Common.one_le_mul _ _ (pw_one_le hB (num 15*f))
      (pw_one_le (Common.one_le_mul S P hS (le_trans hT Plo)) (scaledExponent m f))
  have hE : Γ ⊢[PRAAx] le one E := Common.one_le_mul two f Common.one_le_two guards.andE₂.andE₁
  have args := cofinal_argument_bounds s x t R S P T pair Rlo Rhi Plo Phi
  have powers := target_power_bounds m f (length (fixedPlaces s x t)) b w (M*R*T) (S*P)
    guards.andE₁ hB wLo wHi weights.andE₁ args.andE₁ args.andE₂
  exact .andI hV (.andI hE powers)

/-! ### The prime of the rounded interval -/

/-- The rounded interval of the integral-discriminant target contains a prime of the class. -/
theorem integral_supply (s : Inputs) (x t D P T : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (twistDivides : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hT : Γ ⊢[PRAAx] le one T)
    (Dlo : Γ ⊢[PRAAx] le one D)
    (Dhi : Γ ⊢[PRAAx] le D (pw (conductor s.leftModulus x*s.twist)
      (levelPower (fullCount s.leftModulus x))))
    (Plo : Γ ⊢[PRAAx] le T P) (Phi : Γ ⊢[PRAAx] le P (cofinalBase s x t*T)) :
    let U := integralNumerator s x t D T
    let V := integralDenominator s x t P
    let E := levelPower (fullCount s.leftModulus x)
    let W := windowWidth s x t
    Γ ⊢[PRAAx] intervalAvailable (progressionModulus s.leftModulus s.twist x) (roundUp U V E)
      (upper U V E W) := by
  intro U V E W
  have sixteen := sixteen_of_orig s.leftModulus orig
  have principal : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x := le_trans (le_add_right _ _) large
  have pair := principal_norm_above_cutoff s x t srcF srcG large sixteen twistDivides
  have bounds := integral_power_bounds s x t D P T srcF srcG principal orig hT Dlo Dhi Plo Phi pair
  exact supply_of_power_bounds s x t U V srcF srcG large sixteen twistDivides bounds.andE₁
    bounds.andE₂.andE₁ bounds.andE₂.andE₂.andE₁ bounds.andE₂.andE₂.andE₂

/-! ### The final level -/

/-- **The final level from two rational observations**, with no prime-supply hypothesis. -/
theorem selected_level_at_cofinal_power (s : Inputs) (x t R S P T : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (twistDivides : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hS : Γ ⊢[PRAAx] le one S) (hT : Γ ⊢[PRAAx] le one T)
    (Rlo : Γ ⊢[PRAAx] le S R) (Rhi : Γ ⊢[PRAAx] le R (cofinalBase s x t*S))
    (Plo : Γ ⊢[PRAAx] le T P) (Phi : Γ ⊢[PRAAx] le P (cofinalBase s x t*T)) :
    let U := FinalLevelCofinalPower.numerator s x t R T
    let V := FinalLevelCofinalPower.denominator s x t S P
    let E := levelPower (fullCount s.leftModulus x)
    let W := windowWidth s x t
    let Q := progressionModulus s.leftModulus s.twist x
    let p := selectInterval Q (roundUp U V E) (upper U V E W)
    Γ ⊢[PRAAx] intervalRow p Q (roundUp U V E) (upper U V E W) ⋏
      (betaReal p*betaReal p+betaImag p*betaImag p ≐ p) ⋏
      le U (V*pw p E) ⋏ le (V*pw p E) (U*pw (pw two (succ W)) E) := by
  have sixteen := sixteen_of_orig s.leftModulus orig
  have principal : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x := le_trans (le_add_right _ _) large
  have pair := principal_norm_above_cutoff s x t srcF srcG large sixteen twistDivides
  have bounds := cofinal_power_bounds s x t R S P T srcF srcG principal orig hS hT Rlo Rhi Plo Phi
    pair
  exact final_level_at_cofinal_power s x t R S P T srcF srcG principal orig hS hT Rlo Rhi Plo Phi
    pair (supply_of_power_bounds s x t _ _ srcF srcG large sixteen twistDivides bounds.andE₁
      bounds.andE₂.andE₁ bounds.andE₂.andE₂.andE₁ bounds.andE₂.andE₂.andE₂)

/-- **The final level from the integral discriminant and one observation of `2π`**, with no
prime-supply hypothesis. -/
theorem selected_level_at_integral_discriminant (s : Inputs) (x t D P T : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (twistDivides : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hT : Γ ⊢[PRAAx] le one T)
    (Dlo : Γ ⊢[PRAAx] le one D)
    (Dhi : Γ ⊢[PRAAx] le D (pw (conductor s.leftModulus x*s.twist)
      (levelPower (fullCount s.leftModulus x))))
    (Plo : Γ ⊢[PRAAx] le T P) (Phi : Γ ⊢[PRAAx] le P (cofinalBase s x t*T)) :
    let U := integralNumerator s x t D T
    let V := integralDenominator s x t P
    let E := levelPower (fullCount s.leftModulus x)
    let W := windowWidth s x t
    let Q := progressionModulus s.leftModulus s.twist x
    let p := selectInterval Q (roundUp U V E) (upper U V E W)
    Γ ⊢[PRAAx] intervalRow p Q (roundUp U V E) (upper U V E W) ⋏
      (betaReal p*betaReal p+betaImag p*betaImag p ≐ p) ⋏
      le U (V*pw p E) ⋏ le (V*pw p E) (U*pw (pw two (succ W)) E) := by
  have sixteen := sixteen_of_orig s.leftModulus orig
  have principal : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x := le_trans (le_add_right _ _) large
  have pair := principal_norm_above_cutoff s x t srcF srcG large sixteen twistDivides
  exact final_level_at_integral_discriminant s x t D P T srcF srcG principal orig hT Dlo Dhi Plo
    Phi pair (integral_supply s x t D P T srcF srcG large orig twistDivides hT Dlo Dhi Plo Phi)

/-- **The final level at the computed observation of `2π`**, with no prime-supply hypothesis: the
selected prime, its two-square norm, and the powered target bounds at every later arctangent
grid `j`. -/
theorem selected_level_at_pi_bracket (s : Inputs) (x t D j : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (twistDivides : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (Dlo : Γ ⊢[PRAAx] le one D)
    (Dhi : Γ ⊢[PRAAx] le D (pw (conductor s.leftModulus x*s.twist)
      (levelPower (fullCount s.leftModulus x))))
    (later : Γ ⊢[PRAAx] le (piPrecision s x) j) :
    let k := piPrecision s x
    let U := integralNumerator s x t D (FinalLevelPiBracket.denominator k)
    let V := integralDenominator s x t (FinalLevelPiBracket.numerator k)
    let E := levelPower (fullCount s.leftModulus x)
    let W := windowWidth s x t
    let Q := progressionModulus s.leftModulus s.twist x
    let p := selectInterval Q (roundUp U V E) (upper U V E W)
    let A := integralNumerator s x t D (FinalLevelPiBracket.piDen j)
    let B := integralDenominator s x t (two*FinalLevelPiBracket.piNum j)
    Γ ⊢[PRAAx] intervalRow p Q (roundUp U V E) (upper U V E W) ⋏
      (betaReal p*betaReal p+betaImag p*betaImag p ≐ p) ⋏
      le A (B*pw p E) ⋏ le (B*pw p E) (A*pw (pw two (succ (succ W))) E) := by
  let k := piPrecision s x
  let K := scaledExponent (nearRank x) (fullCount s.leftModulus x)
  let P := FinalLevelPiBracket.numerator k
  let T := FinalLevelPiBracket.denominator k
  let b := cofinalBase s x t
  let W := windowWidth s x t
  have sixteen := sixteen_of_orig s.leftModulus orig
  have principal : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x := le_trans (le_add_right _ _) large
  have pair := principal_norm_above_cutoff s x t srcF srcG large sixteen twistDivides
  have sizes := FinalLevelPiBracket.size_bounds k
    (FinalLevelPiBracket.precision_positive (Γ := Γ) K)
  have room := cofinal_width_reserve s x t srcF srcG (le_trans (le_add_right _ _) principal)
  have three : Γ ⊢[PRAAx] le (num 3) (pw (W+two) two) := le_trans
    (le_congr (.eqRefl _) (pw_numeral 2 2).eqSymm (le_succ_self (num 3)))
    (pw_le_pw two (le_add_left two W))
  have bEight : Γ ⊢[PRAAx] le (num 8) b :=
    le_trans (le_congr (pw_numeral 2 3) (.eqRefl _) (pw_le_pw_exp Common.one_le_two three)) room
  have Plo : Γ ⊢[PRAAx] le T P := le_trans
    (le_congr (one_mul T) (.eqRefl _) (mul_le_mul_right T Common.one_le_two)) sizes.andE₂.andE₁
  have Phi : Γ ⊢[PRAAx] le P (b*T) := le_trans sizes.andE₂.andE₂ (mul_le_mul_right T bEight)
  exact final_level_at_pi_bracket s x t D j srcF srcG principal orig Dlo Dhi pair later
    (integral_supply s x t D P T srcF srcG large orig twistDivides sizes.andE₁ Dlo Dhi Plo Phi)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SelectedLevelFinalPrime
