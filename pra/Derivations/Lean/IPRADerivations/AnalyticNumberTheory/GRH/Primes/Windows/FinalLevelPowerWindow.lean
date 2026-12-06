import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.FinalLevelRationalCutoff
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.FinalLevelPrime

/-! Attach the original final norm certificate to a prime in the
integer window obtained by rounding the powered level target. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinalLevelPowerWindow

open_ipra
open PrincipalLevelPrimeWindowScan (intervalAvailable intervalRow selectInterval)
open PrincipalLevelModulus (progressionModulus)
open PrincipalLevelSplitRoot (betaReal betaImag)
open FinalLevelRationalCutoff (roundUp round_up_factor_two round_up_lower)
open FinalLevelPrime (final_level_of_interval)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def upper (U V E W : PTm n) : PTm n := roundUp U V E*pw two W

/-- Every integer in the rounded interval exceeds the rational
root and stays within the factor two allowed for rounding, in
addition to the supplied dyadic window ratio. -/
theorem rounded_interval_bounds (U V E W p : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hU : Γ ⊢[PRAAx] le V U) (hE : Γ ⊢[PRAAx] le one E)
    (lo : Γ ⊢[PRAAx] le (roundUp U V E) p)
    (hi : Γ ⊢[PRAAx] le p (upper U V E W)) :
    Γ ⊢[PRAAx] le U (V*pw p E) ⋏ le (V*pw p E) (U*pw (pw two (succ W)) E) := by
  let L := roundUp U V E
  let W₂ := pw two W
  have lower := le_trans (round_up_lower U V E hV hE) (mul_le_mul_left V (pw_le_pw E lo))
  have read : Γ ⊢[PRAAx] V*pw (upper U V E W) E ≐ (V*pw L E)*pw W₂ E :=
    (congrMul (.eqRefl _) (pw_mul_bases L W₂ E)).eqTrans (mul_assoc _ _ _).eqSymm
  have cap := mul_le_mul_right (pw W₂ E) (round_up_factor_two U V E hU)
  have factor : Γ ⊢[PRAAx] (pw two E*U)*pw W₂ E ≐ U*pw (pw two (succ W)) E := by
    have regroup : Γ ⊢[PRAAx] (pw two E*U)*pw W₂ E ≐ U*(pw W₂ E*pw two E) := by ipra_ring
    exact regroup.eqTrans (congrMul (.eqRefl _) ((pw_mul_bases W₂ two E).eqSymm.eqTrans
      (congrAp2 powF (.eqRefl E) (pw_succ two W).eqSymm)))
  exact .andI lower (le_trans (le_congr (.eqRefl _) read (mul_le_mul_left V (pw_le_pw E hi)))
    (le_congr (.eqRefl _) factor cap))

/-- Replacing `U/V` by a smaller powered target `A/B` within a factor
two costs one more binary step in the unpowered width. -/
theorem transfer_rounded_bounds (U V A B E W p : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hE : Γ ⊢[PRAAx] le one E)
    (compare : Γ ⊢[PRAAx] le (A*V) (U*B) ⋏ le (U*B) (two*A*V))
    (range : Γ ⊢[PRAAx] le U (V*pw p E) ⋏ le (V*pw p E) (U*pw (pw two (succ W)) E)) :
    Γ ⊢[PRAAx] le A (B*pw p E) ⋏ le (B*pw p E) (A*pw (pw two (succ (succ W))) E) := by
  let L := pw (pw two (succ W)) E
  let H := pw (pw two (succ (succ W))) E
  let P := pw p E
  have cap : Γ ⊢[PRAAx] le (two*L) H := by
    have read : Γ ⊢[PRAAx] H ≐ L*pw two E :=
      (congrAp2 powF (.eqRefl _) (pw_succ two (succ W))).eqTrans (pw_mul_bases _ _ _)
    exact le_congr (mul_comm L two) read.eqSymm (mul_le_mul_left L (le_base_pw hE))
  have lower : Γ ⊢[PRAAx] le (V*A) (V*(B*P)) :=
    le_trans (le_congr (mul_comm A V) (.eqRefl _) compare.andE₁)
      (le_congr (mul_comm B U) (by ipra_ring) (mul_le_mul_left B range.andE₁))
  have first : Γ ⊢[PRAAx] le (V*(B*P)) ((U*B)*L) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left B range.andE₂)
  have last : Γ ⊢[PRAAx] le ((two*A*V)*L) (V*(A*H)) :=
    le_congr (by ipra_ring) (mul_assoc V A H) (mul_le_mul_left (V*A) cap)
  have upper := le_trans first (le_trans (mul_le_mul_right L compare.andE₂) last)
  exact .andI (mul_le_cancel_at (Common.pos_of_one_le hV) lower)
    (mul_le_cancel_at (Common.pos_of_one_le hV) upper)

/-- Of the primes in the exact rounded interval, choose the first
one in the original progression and compute its norm coordinates. -/
theorem final_level_for_power (q d x U V E W : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] le one d)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) q)
    (hV : Γ ⊢[PRAAx] le one V) (hU : Γ ⊢[PRAAx] le V U) (hE : Γ ⊢[PRAAx] le one E)
    (supply : Γ ⊢[PRAAx] intervalAvailable (progressionModulus q d x) (roundUp U V E) (upper U V E W)) :
    let Q := progressionModulus q d x
    let p := selectInterval Q (roundUp U V E) (upper U V E W)
    Γ ⊢[PRAAx] intervalRow p Q (roundUp U V E) (upper U V E W) ⋏
      (betaReal p*betaReal p+betaImag p*betaImag p ≐ p) ⋏
      le U (V*pw p E) ⋏ le (V*pw p E) (U*pw (pw two (succ W)) E) := by
  intro Q p
  have prime := final_level_of_interval q d x _ _ hq hd orig supply
  have row := prime.andE₁
  exact .andI row (.andI prime.andE₂
    (rounded_interval_bounds U V E W p hV hU hE row.andE₂.andE₂.andE₁ row.andE₂.andE₂.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinalLevelPowerWindow
