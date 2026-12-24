import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonTwistScale
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiPowerCeiling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryClassOrder

/-! # The positive twist integer at the ordinary query

The place count bounds the totient of the conductor. The elementary
quadratic estimate for the totient then puts the conductor times the
selected prime below x^26. This and the rank bound suffice to pay for
the entire product, without a determinant nonvanishing assumption. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open NewtonUnitMatrix (charge charge_at_scale)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (auxiliaryRank admissible_rank_bounds placePeriod)
open Totient (modulus_le_power)

variable (q : Request)

def twistModulus :=
  conductor q.movingInputs.leftModulus cutoffCoordinate*q.movingInputs.twist

def twistInteger := charge (twistModulus q) (num 5*auxiliaryRank cutoffCoordinate)

theorem twist_integer_bounds (t : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N) :
    [q.supplyGuard t] ⊢[PRAAx] le one (twistInteger q) ⋏
      le (twistInteger q) (pw two (pw cutoffCoordinate (num 2000))) := by
  let x := cutoffCoordinate
  let s := q.movingInputs
  let m := conductor s.leftModulus x
  ipra_rcases trace_query_size q t as ⟨hx,twist,count⟩
  have h₂ : [q.supplyGuard t] ⊢[PRAAx] le two x := le_trans (by ipra_le!) hx
  have pos := le_trans Common.one_le_two h₂
  have src := (q.supply_sources t).andE₁
  have hm : [q.supplyGuard t] ⊢[PRAAx] le one m := by
    ipra_pos with [src.andE₁] using [m,conductor,placePeriod]
  have res : [q.supplyGuard t] ⊢[PRAAx] rem s.twist (num 18480) ≐ num 9239 :=
    (query_twist_residue q hN).wk
  have large := (OrdinaryTwistParameter.coefficient_spec res).andE₂.andE₂.andE₂
  have six : [q.supplyGuard t] ⊢[PRAAx] le (num 6) (twistModulus q) :=
    le_trans (le_trans (by ipra_le 6) large)
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right s.twist hm))
  have con : [q.supplyGuard t] ⊢[PRAAx] le m (pw x (num 25)) :=
    le_congr (.eqRefl _) (congrAp2 powF (by ipra_ring) (.eqRefl x))
      (modulus_le_power (N := m) (a := num 12) h₂ count)
  have small := le_congr (.eqRefl _) (pw_succ x (num 25)).eqSymm (Common.mul_le_mul con twist)
  have hr := (admissible_rank_bounds x pos).andE₂.andE₂.andE₂.andE₁
  have fifteen : [q.supplyGuard t] ⊢[PRAAx] le (num 15) x := le_trans (by ipra_le!) hx
  have top : [q.supplyGuard t] ⊢[PRAAx] le (num 5*auxiliaryRank x) (pw x (num 6)) :=
    le_trans (mul_le_mul_left (num 5) hr) (le_congr (by ipra_ring) (pw_succ x (num 5)).eqSymm
      (mul_le_mul_left (pw x (num 5)) fifteen))
  exact charge_at_scale (a := num 26) six (le_trans (by ipra_le!) hx) small
    (le_trans top (pw_le_pw_exp pos (by ipra_le 20))) (by ipra_le 1270)

#print axioms twist_integer_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
