import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerFinalSupply
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SelectedLevelRoundedRange
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.FinalLevelCofinalPower

/-!
# The prime supply of the rounded final-level window at the cofinal base

Notation: `q = s.leftModulus`, `d = s.twist`, `k = nearExponent t`, `b = cofinalBase s x t`,
`W = windowWidth s x t`, `m = nearRank x`, `Q = progressionModulus q d x = (q·d)^(2·(fieldExponent x + 6))`,
`E = levelPower (fullCount q x)` and `A = towerExponent s t = windowPower q d k + 13`.

The final level asks for a prime `p ≡ 1 (mod Q)` in the interval
`[roundUp U V E, roundUp U V E · 2^W]`, for a powered target `U/V` with
`V · (b^m)^E ≤ U ≤ V · (b^(24·m))^E`. This module derives that prime from the fixed-base tower
statement `PrimeWindowTowerFinalSupply.tower_supply_at`.

* `tower_exponent_room`: `k + 15 ≤ A`.
* `cofinal_power_range`: `1 ≤ m`, `2^W ≤ b^m` and `2 · b^(24·m) ≤ 2^(W^A)`, above the cutoff
  `cutoffWithPrincipal s t`. The inputs are `2^((W+2)^2) ≤ b` (`cofinal_width_reserve`),
  `b^10 · 2^W ≤ 2^(W^13)` (`cofinal_window_range` at the window index `0`), `m ≤ m^2 ≤ 4·x`,
  `x < a^(k+1)` with `a^2 = W`, and `62501 ≤ a`.
* `cofinal_start_supply`: `startSupply Q W A` above the cutoff `cutoffWithSupply supplyThreshold s t`,
  from `tower_supply_at` at the base `q·d`, the level `2·(fieldExponent x + 6)` and the exponent `A`.
  These are the parameters at which `PrimeWindowSupplyCofinal` already uses the tower statement, so
  the cutoff is not enlarged.
* `supply_of_power_bounds`: the interval statement
  `intervalAvailable Q (roundUp U V E) (upper U V E W)` for every `U`, `V` with `1 ≤ V`, `1 ≤ E`
  and the two displayed power bounds.

Hypotheses that remain: the two `source` guards, `16 ∣ q`, `q ∣ 2·(d+1)`, the cutoff floor, and in
`supply_of_power_bounds` the bounds on `U`, `V`, `E` in its signature. No prime-distribution
hypothesis remains.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SelectedLevelCofinalSupply

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (blog)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' dvd_trans' eq_of_dvd')
open FinalLevelCofinalPower (cofinal_width_reserve)
open FinalLevelPlaceCount (fullCount)
open FinalLevelRationalCutoff (roundUp)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderAdmissibleRanks (admissible_rank_bounds nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cofinal_guards cutoffFloor nearExponent)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase cofinal_modulus_bound cofinal_window_range
  cutoffWithPrincipal windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrincipalLevelModulus (progressionModulus windowPower)
open PrincipalLevelPrimeWindowScan (intervalAvailable)
open PrimeWindowSupplyCofinal (cutoffWithSupply towerBase towerExponent towerLevel width_ge)
open PrimeWindowSupplyReduction (startSupply)
open PrimeWindowTowerFinalSubstitution (inst_supply_threshold supplyThreshold)
open PrimeWindowTowerFinalSupply (tower_supply_at)
open SelectedLevelRoundedRange (round_up_between rounded_interval_of_start_supply window_range)

variable {Γ : List (Fm PTm 1)}

/-- The exponent of the tower statement exceeds the near exponent by at least fifteen. -/
theorem tower_exponent_room (s : Inputs) (t : PTm 1) :
    Γ ⊢[PRAAx] le (succ (num 13+succ (nearExponent t))) (towerExponent s t) := by
  let k := nearExponent t
  have small : Γ ⊢[PRAAx] le (succ k+one) (num 11*succ k+num 28) :=
    le_of_eq_add (d := num 10*succ k+num 27) (by ipra_ring)
  have scaled : Γ ⊢[PRAAx] le (num 11*succ k+num 28) (windowPower s.leftModulus s.twist k) :=
    le_congr (one_mul (num 11*succ k+num 28)) (.eqRefl _)
      (mul_le_mul_right (num 11*succ k+num 28)
        (Common.one_le_succ (blog (s.leftModulus*s.twist))))
  have shifted : Γ ⊢[PRAAx] le ((succ k+one)+num 13) (towerExponent s t) :=
    add_le_add_right (num 13) (le_trans small scaled)
  exact le_congr (by ipra_ring) (.eqRefl _) shifted

/-- The range guards of the tower statement for the powers of the cofinal base that bracket the
rounded root of the final level. -/
theorem cofinal_power_range (s : Inputs) (x t : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (sixteen : Γ ⊢[PRAAx] dvd (num 16) s.leftModulus)
    (twistDivides : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one))) :
    let b := cofinalBase s x t
    let m := nearRank x
    let W := windowWidth s x t
    Γ ⊢[PRAAx] le one m ⋏ le (pw two W) (pw b m) ⋏
      le (two*pw b (num 24*m)) (pw two (pw W (towerExponent s t))) := by
  intro b m W
  let k := nearExponent t
  let a := (atNear s x t).geometry.scale
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) large
  have floor : Γ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) places
  have guards := cofinal_guards s x t floor
  have aLarge : Γ ⊢[PRAAx] le (num 62501) a := guards.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have ha : Γ ⊢[PRAAx] le one a := le_trans (Common.one_le_succ (num 62500)) aLarge
  have aW : Γ ⊢[PRAAx] le a W := le_base_pw Common.one_le_two
  have wide : Γ ⊢[PRAAx] le (num 97) W :=
    le_trans (le_of_eq_add (d := num 62404) (by ipra_ring)) (le_trans aLarge aW)
  have hm : Γ ⊢[PRAAx] le one m := pw_one_le Common.one_le_two _
  have hx : Γ ⊢[PRAAx] le one x := le_trans (pw_one_le ha k) guards.andE₁.andE₁
  have ranks := admissible_rank_bounds x hx
  have below : Γ ⊢[PRAAx] le x (pw W (succ k)) :=
    le_trans (le_of_lt guards.andE₁.andE₂) (pw_le_pw (succ k) aW)
  have square : Γ ⊢[PRAAx] le (m*m) (num 4*x) := ranks.andE₂.andE₁
  have rank : Γ ⊢[PRAAx] le m (num 4*pw W (succ k)) :=
    le_trans (le_congr (Common.mul_one_right m) (.eqRefl _) (mul_le_mul_left m hm))
      (le_trans square (mul_le_mul_left (num 4) below))
  have inner : Γ ⊢[PRAAx] le W (pw (W+two) two) :=
    le_trans (le_add_right W two) (le_base_pw Common.one_le_two)
  have reserve : Γ ⊢[PRAAx] le (pw two W) b :=
    le_trans (pw_le_pw_exp Common.one_le_two inner) (cofinal_width_reserve s x t srcF srcG places)
  have last : Γ ⊢[PRAAx] le (pw b (num 10)*pw two ((two*zero+one)*W)) (pw two (pw W (num 13))) :=
    (cofinal_window_range s x t zero srcF srcG large sixteen twistDivides (zero_le _)).andE₂
  have tenth : Γ ⊢[PRAAx] le (pw b (num 10)) (pw b (num 10)*pw two ((two*zero+one)*W)) :=
    le_congr (Common.mul_one_right (pw b (num 10))) (.eqRefl _)
      (mul_le_mul_left (pw b (num 10)) (pw_one_le Common.one_le_two ((two*zero+one)*W)))
  have cap : Γ ⊢[PRAAx] le b (pw two (pw W (num 13))) :=
    le_trans (le_base_pw (Common.one_le_succ (num 9))) (le_trans tenth last)
  exact .andI hm (window_range b m W k (towerExponent s t) hm reserve cap rank wide
    (tower_exponent_room s t))

/-- Above the supply cutoff, the tower statement supplies a prime `p ≡ 1` modulo the progression
modulus in every dyadic window `[L, 2^W·L]` with `2^W ≤ L ≤ 2^(W^A)`, `A = towerExponent s t`. -/
theorem cofinal_start_supply (s : Inputs) (x t : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (sixteen : Γ ⊢[PRAAx] dvd (num 16) s.leftModulus) :
    Γ ⊢[PRAAx] startSupply (progressionModulus s.leftModulus s.twist x) (windowWidth s x t)
      (towerExponent s t) := by
  let q := s.leftModulus
  let d := s.twist
  let W := windowWidth s x t
  have principal : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x := le_trans (le_add_right _ _) large
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) principal
  have floor : Γ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) places
  have aLarge := (cofinal_guards s x t floor).andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hW : Γ ⊢[PRAAx] le one W :=
    pw_one_le (le_trans (Common.one_le_succ (num 62500)) aLarge) two
  have hq : Γ ⊢[PRAAx] le one q := srcF.andE₁
  have hd : Γ ⊢[PRAAx] le one d := le_trans Common.one_le_two srcF.andE₂.andE₁.andE₁
  have hM : Γ ⊢[PRAAx] le one (towerBase s) := Common.one_le_mul q d hq hd
  have h4 := Common.pos_of_one_le
    (Common.one_le_mul (Γ := Γ) two two Common.one_le_two Common.one_le_two)
  have h16 : Γ ⊢[PRAAx] num 16 ≐ succ (pred (num 16)) := Common.succ_pos (num 15)
  have fourQ : Γ ⊢[PRAAx] dvd (two*two) q :=
    dvd_trans' h4 h16
      (dvd_of_eq' h4 (show Γ ⊢[PRAAx] num 16 ≐ (two*two)*(two*two) by ipra_ring)) sixteen
  have four : Γ ⊢[PRAAx] dvd (two*two) (towerBase s) :=
    dvd_of_eq' h4 ((congrMul (eq_of_dvd' h4 fourQ) (.eqRefl d)).eqTrans (mul_assoc _ _ _))
  have he : Γ ⊢[PRAAx] le two (towerLevel x) :=
    le_congr (Common.mul_one_right two) (.eqRefl _)
      (mul_le_mul_left two (le_trans (Common.one_le_succ (num 5)) (le_add_left _ _)))
  have level : Γ ⊢[PRAAx] le (pw (towerBase s) (towerLevel x)) (pw W (towerExponent s t)) :=
    le_trans (cofinal_modulus_bound s x t floor) (pw_le_pw_exp hW (le_add_right _ _))
  have thr : Γ ⊢[PRAAx] le (inst2 supplyThreshold (towerBase s) (towerExponent s t)) W :=
    width_ge s x t _ (le_trans (le_add_left _ _) large)
  rw [inst_supply_threshold] at thr
  exact tower_supply_at (towerBase s) (towerExponent s t) (towerLevel x) W hM four he level thr

/-- **The prime of the rounded final-level window.** For every powered target `U/V` bracketed by
the `E`-th powers of `b^m` and `b^(24·m)`, the interval `[roundUp U V E, roundUp U V E · 2^W]`
contains a prime `p ≡ 1` modulo the progression modulus. -/
theorem supply_of_power_bounds (s : Inputs) (x t U V : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (sixteen : Γ ⊢[PRAAx] dvd (num 16) s.leftModulus)
    (twistDivides : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hV : Γ ⊢[PRAAx] le one V)
    (hE : Γ ⊢[PRAAx] le one (levelPower (fullCount s.leftModulus x)))
    (lower : Γ ⊢[PRAAx] le (V*pw (pw (cofinalBase s x t) (nearRank x))
      (levelPower (fullCount s.leftModulus x))) U)
    (upper : Γ ⊢[PRAAx] le U (V*pw (pw (cofinalBase s x t) (num 24*nearRank x))
      (levelPower (fullCount s.leftModulus x)))) :
    let E := levelPower (fullCount s.leftModulus x)
    let W := windowWidth s x t
    Γ ⊢[PRAAx] intervalAvailable (progressionModulus s.leftModulus s.twist x) (roundUp U V E)
      (FinalLevelPowerWindow.upper U V E W) := by
  intro E W
  let b := cofinalBase s x t
  let m := nearRank x
  have principal : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x := le_trans (le_add_right _ _) large
  have range := cofinal_power_range s x t srcF srcG principal sixteen twistDivides
  have start : Γ ⊢[PRAAx] le (pw two W) (pw b m) := range.andE₂.andE₁
  have stop : Γ ⊢[PRAAx] le (two*pw b (num 24*m)) (pw two (pw W (towerExponent s t))) :=
    range.andE₂.andE₂
  have hB : Γ ⊢[PRAAx] le one (pw b m) := le_trans (pw_one_le Common.one_le_two W) start
  have between := round_up_between U V E (pw b m) (pw b (num 24*m)) hV hE hB lower upper
  exact rounded_interval_of_start_supply (progressionModulus s.leftModulus s.twist x) U V E W
    (towerExponent s t) (cofinal_start_supply s x t srcF large sixteen)
    (le_trans start between.andE₁) (le_trans between.andE₂ stop)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SelectedLevelCofinalSupply
