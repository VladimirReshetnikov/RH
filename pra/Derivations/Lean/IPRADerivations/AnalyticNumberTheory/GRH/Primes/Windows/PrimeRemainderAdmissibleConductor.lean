import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCofinalNearScale

/-! Read the original conductor multiplier from the computed field
exponent and ternary place period. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderAdmissibleConductor

open_ipra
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
  have ranks := admissible_rank_bounds n (by ipra_pos with [hn])
  ipra_rcases ranks as ⟨r1, r2, _, _, PRead⟩
  have square : Δ ⊢[PRAAx] le two (m*m) := by ipra_le! with [hn, r1]
  have hm : Δ ⊢[PRAAx] le two m := by
    refine .orE (lt_or_le one m) Prf.hyp0 ?_
    have small : (le m one :: Δ) ⊢[PRAAx] le (m*m) one := by
      ipra_le! with [(Prf.hyp0 : (le m one :: Δ) ⊢[PRAAx] le m one)]
    exact le_lt_absurd _ small square.wk
  have Ptwo : Δ ⊢[PRAAx] le (pw two one) P := le_congr (pw_one two).eqSymm PRead.eqSymm
    (le_trans hm (le_base_pw (by ipra_pos : Δ ⊢[PRAAx] le one (num 22))))
  have period := place_period_bounds s (le_of_pw_two_le Ptwo)
  have positive : Δ ⊢[PRAAx] le one (conductor q n) := by
    have hP : Δ ⊢[PRAAx] le one P := by ipra_pos using [P]
    ipra_pos with [hq, period.andE₁, hP] using [conductor, s, J, P]
  have conductorP : Δ ⊢[PRAAx] le (conductor q n) ((num 243*q)*(P*P)) := by
    ipra_le! with [period.andE₂, amplitude_absorb s] using [conductor, s, J, P]
  have PPair : Δ ⊢[PRAAx] P*P ≐ pw (m*m) (num 22) :=
    (congrMul PRead PRead).eqTrans (pw_mul_bases m m (num 22)).eqSymm
  have squareTop : Δ ⊢[PRAAx] le (m*m) (n*n) := by ipra_le! with [r2, hn]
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
  ipra_rcases guards as ⟨⟨gPow, gLt⟩, gWin, _, modAt, _, scaleLo, scaleHi⟩
  have h6 : Γ ⊢[PRAAx] le (num 6) k := by ipra_le! using [k, nearExponent]
  have power := le_trans (pw_le_pw_exp (by ipra_pos with [scaleLo]) h6) gPow
  have nLarge : Γ ⊢[PRAAx] le (num 243) n := by
    have hba := le_base_pw (a := a) (by ipra_pos : Γ ⊢[PRAAx] le one (num 6))
    ipra_le! with [scaleLo, hba, power]
  have QPower := conductor_power s.leftModulus n srcF.andE₁ (le_trans modAt power) nLarge
  have place := place_ratio_payment a a₀ u c s.leftModulus smallScale smallPlaces modAt
  have w := paired_integer_window config u c srcF srcG gWin hu place
  have budget : Γ ⊢[PRAAx] le (succ k*num 46) a := by ipra_le! with [scaleHi]
  exact .andI QPower.andE₁ (le_trans QPower.andE₂
    (near_power_le_far a n N (succ k) (num 46) (le_of_lt gLt) budget w.andE₁.andE₁))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderAdmissibleConductor
