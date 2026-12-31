import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryProjectorCharge
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrime
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactorVectorSupport
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowerOrder

/-! # Support of the ordinary level defect

The selected prime dominates both auxiliary level primes and every
factor in the centered interval. The original prime cutoff therefore
recovers the whole defect, including the powers on the interval. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.Pochhammer (centered centered_factorial bounds)
open LeanProofs.IPRA.Analysis.RationalNonnegativePowerOrder (natural_power_order_reflect)
open FactorialSupport (below below_of_lt below_mul below_pow below_fact below_dvd)
open FactorVector (R reconstruct_of_below)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (nearRank auxiliaryRank admissible_rank_bounds)
open SpreadRamifiedIndex (firstLevelPrime secondLevelPrime level_primes)
open TerminalGainArchCofinal (level)
open TerminalRateHeckeBudget (base_large defectInput gapCube)

section

variable {n : ℕ} {Γ : List (Fm PTm n)} {x r b p q N : PTm n}

private theorem defect_radius (hx : Γ ⊢[PRAAx] le (num 4) x)
    (hr : Γ ⊢[PRAAx] le r (num 3*pw x (num 5)))
    (hb : Γ ⊢[PRAAx] le (pw x (num 1000000)) b) :
    Γ ⊢[PRAAx] le (num 30*gapCube r) b := by
  have hx₁ := le_trans (Common.one_le_succ (num 3)) hx
  have r6 : Γ ⊢[PRAAx] le r (pw x (num 6)) :=
    le_trans hr (le_congr (mul_comm _ _) (pw_succ x (num 5)).eqSymm
      (mul_le_mul_left _ (le_trans (le_succ_self (num 3)) hx)))
  have e : Γ ⊢[PRAAx] le (gapCube r) (pw x (num 144)) := by
    have up := pw_le_pw (num 3) (pw_le_pw (num 8) r6)
    exact le_congr (.eqRefl _) ((pw_pow _ _ _).eqTrans ((pw_pow _ _ _).eqTrans
      (congrAp2 powF (by ipra_ring) (.eqRefl _)))) up
  have c : Γ ⊢[PRAAx] le (num 30) (pw x (num 3)) :=
    le_trans (by ipra_le! : Γ ⊢[PRAAx] le (num 30) (num 64))
      (le_congr (pw_numeral 4 3) (.eqRefl _) (pw_le_pw _ hx))
  refine le_trans (Common.mul_le_mul c e) (le_trans ?_ hb)
  ipra_pow_le with [hx₁]

private theorem defect_input_below (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p)
    (qwin : Γ ⊢[PRAAx] le q (pw b (num 11))) (pwin : Γ ⊢[PRAAx] le p (pw b (num 11)))
    (hb : Γ ⊢[PRAAx] le two b) (radius : Γ ⊢[PRAAx] le (num 30*gapCube r) b)
    (high : Γ ⊢[PRAAx] lt (pw b (num 11)) N) :
    Γ ⊢[PRAAx] below (defectInput q p b r) N := by
  let a := num 30*gapCube r
  have fit : Γ ⊢[PRAAx] lt (two*b) N := by
    have sq := le_congr (.eqRefl _) (Common.pw_two b).eqSymm (mul_le_mul_right b hb)
    exact lt_of_le_of_lt (le_trans sq
      (pw_le_pw_exp (le_trans Common.one_le_two hb) (by ipra_le!))) high
  have endpt : Γ ⊢[PRAAx] lt (b+a) N :=
    lt_of_le_of_lt (show Γ ⊢[PRAAx] le (b+a) (two*b) by ipra_le [a] sl radius) fit
  have pos : Γ ⊢[PRAAx] le one (centered b a) :=
    le_trans (pw_one_le (Common.one_le_succ _) _) (bounds (monus b a) (a+a)).andE₁
  have mid := below_dvd pos (dvd_of_multiple (centered_factorial radius).eqSymm) (below_fact endpt)
  exact below_mul (below_pow b (below_mul
    (below_of_lt hq (lt_of_le_of_lt qwin high))
    (below_of_lt hp (lt_of_le_of_lt pwin high))))
    (below_mul (below_fact fit) (below_pow (gapCube r) mid))

end

variable {Γ : List (Fm PTm 1)} (q : Request)

/-- Keep the power bound in the selection of the field prime. -/
theorem level_prime_power (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let z := principalData q q.tailOrder one
    Γ ⊢[PRAAx] le (pw z.base z.lifts) z.exceptionPrime := by
  let t := q.tailOrder
  have src := (Prf.impI (q.supply_sources t)).ofNil.impE guard
  have bounds := (Prf.impI (field_of_supply q t hN)).ofNil.impE guard
  exact (TerminalRateSelected.selected_power q.movingInputs cutoffCoordinate (movingOrder t) one
    (fieldDiscriminant q.movingInputs) src.andE₁ src.andE₂ guard.andE₂.andE₂
    (selected_query q hN).andE₂.andE₁.ofNil guard.andE₂.andE₁ bounds.andE₁ bounds.andE₂.andE₁).andE₂

private theorem level_window
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let z := principalData q q.tailOrder one
    Γ ⊢[PRAAx] le two z.base ⋏
      le (num 30*gapCube (auxiliaryRank cutoffCoordinate)) z.base ⋏
      lt (pw z.base (num 11)) z.exceptionPrime := by
  let s := q.movingInputs
  let x := cutoffCoordinate
  let t := movingOrder q.tailOrder
  let z := principalData q q.tailOrder one
  have src := (Prf.impI (q.supply_sources q.tailOrder)).ofNil.impE guard
  have large := (Prf.impI (q.supply_large q.tailOrder)).ofNil.impE guard
  have size := ((Prf.impI (trace_query_size q q.tailOrder)).ofNil.impE guard).andE₁
  have wide : Γ ⊢[PRAAx] le (num 144) x :=
    le_trans (le_of_eq_add (d := num 62357) (by ipra_ring)) size
  have hx : Γ ⊢[PRAAx] le (num 4) x := le_trans (by ipra_le!) wide
  have ranks := admissible_rank_bounds x (le_trans (Common.one_le_succ (num 3)) hx)
  have m : Γ ⊢[PRAAx] le (num 12) (nearRank x) :=
    natural_power_order_reflect _ _ two Common.one_le_two
      (le_congr (pw_numeral 12 2).eqSymm (Common.pw_two _).eqSymm
        (le_trans wide ranks.andE₁))
  have base := base_large s x t one (fieldPrime s t) src.andE₁ src.andE₂ large (le_refl one)
  have hb : Γ ⊢[PRAAx] le two z.base :=
    le_trans (le_trans (by ipra_le!) hx) (le_trans (le_base_pw (Common.one_le_succ (num 999999))) base)
  exact ipra_and [hb,defect_radius hx ranks.andE₂.andE₂.andE₂.andE₁ base,
    lt_of_lt_of_le (pw_lt_pw_exp (a := num 11) hb m) (level_prime_power q hN guard)]

theorem level_pair_below_third
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let s := q.movingInputs
    let x := cutoffCoordinate
    let t := movingOrder q.tailOrder
    let N := level s x t (fieldDiscriminant s)
    Γ ⊢[PRAAx] lt (firstLevelPrime s x t) N ⋏ lt (secondLevelPrime s x t) N := by
  intro s x t N
  have src := (Prf.impI (q.supply_sources q.tailOrder)).ofNil.impE guard
  have high := (level_window q hN guard).andE₂.andE₂
  have pair := level_primes s x t (query_modulus q) src guard.andE₂.andE₂ guard.andE₂.andE₁
  exact .andI (lt_of_le_of_lt pair.andE₂.andE₁.andE₁.andE₂ high)
    (lt_of_le_of_lt pair.andE₂.andE₁.andE₂.andE₂ high)

theorem level_defect_below {N : PTm 1}
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (high : Γ ⊢[PRAAx] lt (principalData q q.tailOrder one).exceptionPrime N) :
    Γ ⊢[PRAAx] below (levelDefect q) N := by
  let s := q.movingInputs
  let x := cutoffCoordinate
  let t := movingOrder q.tailOrder
  have src := (Prf.impI (q.supply_sources q.tailOrder)).ofNil.impE guard
  ipra_obtain ⟨hb,radius,up⟩ := level_window q hN guard
  have pair := level_primes s x t (query_modulus q) src guard.andE₂.andE₂ guard.andE₂.andE₁
  exact defect_input_below (le_trans Common.one_le_two pair.andE₁.andE₁.andE₁)
    (le_trans Common.one_le_two pair.andE₁.andE₂.andE₁)
    pair.andE₂.andE₁.andE₁.andE₂ pair.andE₂.andE₁.andE₂.andE₂ hb
    radius (lt_of_le_of_lt (le_of_lt up) high)

theorem level_defect_reconstruct
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let z := principalData q q.tailOrder one
    Γ ⊢[PRAAx] R (succ z.exceptionPrime) (levelDefect q) ≐ levelDefect q :=
  reconstruct_of_below (level_defect_pos q guard) (level_defect_below q hN guard (le_refl _))

#print axioms level_prime_power
#print axioms level_pair_below_third
#print axioms level_defect_below
#print axioms level_defect_reconstruct

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
