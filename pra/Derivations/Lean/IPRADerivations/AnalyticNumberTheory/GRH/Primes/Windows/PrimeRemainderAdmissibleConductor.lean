import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCofinalNearScale

/-! Read the original conductor multiplier from the computed field
exponent and ternary place period. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderAdmissibleConductor

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (positive_product)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (le_of_pw_two_le)
open LeanProofs.IPRA.Foundations.DyadicGain (amplitude_absorb)
open PrimeRemainderAdmissibleRanks (admissible_rank_bounds fieldExponent nearRank placePeriod place_ratio_payment place_period_bounds)
open PrimeRemainderAdmissibleScale (near_power_le_far)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cofinal_guards cutoffFloor nearExponent)
open PrimeRemainderPairedIntegerWindow (paired_integer_window)
open PrimeRemainderPairedNearBound (selectedCutoff)
open PrimeRemainderPairedSourceConfiguration (Inputs)

variable {v : ℕ} {Δ : List (Fm PTm v)}

def conductor (q n : PTm v) : PTm v :=
  let s := fieldExponent n
  q*(num 3*placePeriod s*pw two s)

/-- The original conductor is positive and bounded by an integer
power of the near cutoff. -/
theorem conductor_power (q n : PTm v)
    (hq : Δ ⊢[PRAAx] le one q) (modulus : Δ ⊢[PRAAx] le q n)
    (hn : Δ ⊢[PRAAx] le (num 243) n) :
    Δ ⊢[PRAAx] le one (conductor q n) ⋏ le (conductor q n) (pw n (num 46)) := by
  let m := nearRank n
  let s := fieldExponent n
  let P := pw two s
  let J := placePeriod s
  have h4 : Δ ⊢[PRAAx] le (num 4) n :=
    le_trans (le_of_eq_add (d := num 239) (by ipra_ring)) hn
  have h2 := le_trans (le_of_eq_add (d := two) (by ipra_ring : Δ ⊢[PRAAx] num 4 ≐ two+two)) h4
  have ranks := admissible_rank_bounds n (le_trans Common.one_le_two h2)
  have square : Δ ⊢[PRAAx] le two (m*m) := le_trans h2 ranks.andE₁
  have hm : Δ ⊢[PRAAx] le two m := by
    refine .orE (lt_or_le one m) Prf.hyp0 ?_
    have small : (le m one :: Δ) ⊢[PRAAx] le (m*m) one :=
      le_congr (.eqRefl _) (Common.mul_one_right one) (Common.mul_le_mul Prf.hyp0 Prf.hyp0)
    exact le_lt_absurd _ small square.wk
  have PRead : Δ ⊢[PRAAx] P ≐ pw m (num 22) := ranks.andE₂.andE₂.andE₂.andE₂
  have Ptwo : Δ ⊢[PRAAx] le two P := le_congr (.eqRefl _) PRead.eqSymm
    (le_trans hm (le_base_pw (Common.one_le_succ (num 21))))
  have hs : Δ ⊢[PRAAx] le one s := le_of_pw_two_le (le_congr (pw_one two).eqSymm (.eqRefl _) Ptwo)
  have period := place_period_bounds s hs
  have hJ : Δ ⊢[PRAAx] le one J := le_trans (Common.one_le_succ (num 27*s)) period.andE₁
  have hP : Δ ⊢[PRAAx] le one P := pw_one_le Common.one_le_two _
  have positive := positive_product q _ hq
    (positive_product _ P (positive_product (num 3) J (Common.one_le_succ two) hJ) hP)
  have periodP : Δ ⊢[PRAAx] le J (num 81*P) := le_trans period.andE₂ (mul_le_mul_left (num 81) (amplitude_absorb s))
  have conductorP : Δ ⊢[PRAAx] le (conductor q n) ((num 243*q)*(P*P)) :=
    le_congr (.eqRefl _) (by ipra_ring)
      (mul_le_mul_left q (mul_le_mul_right P (mul_le_mul_left (num 3) periodP)))
  have PPair : Δ ⊢[PRAAx] P*P ≐ pw (m*m) (num 22) :=
    (congrMul PRead PRead).eqTrans (pw_mul_bases m m (num 22)).eqSymm
  have squareTop := le_trans ranks.andE₂.andE₁ (mul_le_mul_right n h4)
  have PTop : Δ ⊢[PRAAx] le (P*P) (pw n (num 44)) :=
    le_congr PPair.eqSymm ((congrAp2 powF (.eqRefl _) (Common.pw_two n).eqSymm).eqTrans
      ((pw_pow n two (num 22)).eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl n)))) (pw_le_pw (num 22) squareTop)
  have top : Δ ⊢[PRAAx] le ((num 243*q)*(P*P)) (pw n (num 46)) :=
    le_congr (.eqRefl _) ((congrMul (Common.pw_two n).eqSymm (.eqRefl _)).eqTrans
      ((pw_add n two (num 44)).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl n))))
      (Common.mul_le_mul (Common.mul_le_mul hn modulus) PTop)
  exact .andI positive (le_trans conductorP top)

variable {Γ : List (Fm PTm 1)}

/-- The conductor of the field at the original near rank is at most
the actual far cutoff selected by the paired window. -/
theorem selected_conductor (s : Inputs) (n t u c a₀ : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffFloor s t) n)
    (hu : Γ ⊢[PRAAx] le one u)
    (smallScale : Γ ⊢[PRAAx] le a₀ (atNear s n t).geometry.scale)
    (smallPlaces : Γ ⊢[PRAAx] le c (u*pw a₀ (num 6))) :
    let Q := conductor s.leftModulus n
    Γ ⊢[PRAAx] le one Q ⋏ le Q (selectedCutoff (atNear s n t) u c) := by
  intro Q
  let config := atNear s n t
  let a := config.geometry.scale
  let N := selectedCutoff config u c
  let k := nearExponent t
  have guards := cofinal_guards s n t large
  have scaleRoom := guards.andE₂.andE₂.andE₂.andE₂.andE₂
  have ha : Γ ⊢[PRAAx] le one a := le_trans (Common.one_le_succ (num 62500)) scaleRoom.andE₁
  have h6 : Γ ⊢[PRAAx] le (num 6) k := le_trans (le_of_eq_add (d := num 62495) (by ipra_ring))
    (le_add_right (num 62501) (num 214*t))
  have power := le_trans (pw_le_pw_exp ha h6) guards.andE₁.andE₁
  have modAt := guards.andE₂.andE₂.andE₂.andE₁
  have nLarge : Γ ⊢[PRAAx] le (num 243) n := le_trans
    (le_of_eq_add (d := num 62258) (by ipra_ring)) (le_trans scaleRoom.andE₁
      (le_trans (le_base_pw (Common.one_le_succ (num 5))) power))
  have QPower := conductor_power s.leftModulus n srcF.andE₁ (le_trans modAt power) nLarge
  have place := place_ratio_payment a a₀ u c s.leftModulus smallScale smallPlaces modAt
  have w := paired_integer_window config u c srcF srcG guards.andE₂.andE₁ hu place
  have smaller : Γ ⊢[PRAAx] le (num 46) (num 1000000) := le_of_eq_add (d := num 999954) (by ipra_ring)
  have budget : Γ ⊢[PRAAx] le (succ k*num 46) a := le_trans
    (le_congr (mul_comm (num 46) (succ k)) (.eqRefl _) (mul_le_mul_right (succ k) smaller)) scaleRoom.andE₂
  exact .andI QPower.andE₁ (le_trans QPower.andE₂
    (near_power_le_far a n N (succ k) (num 46) (le_of_lt guards.andE₁.andE₂) budget w.andE₁.andE₁))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderAdmissibleConductor
