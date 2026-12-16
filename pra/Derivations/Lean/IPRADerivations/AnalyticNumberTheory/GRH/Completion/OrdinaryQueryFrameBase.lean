import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDimension
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadMassCofinal

/-! # The frame radices fit at the ordinary cutoff

The conductor bounds the number of places by x^46. The selected
off-place weight is at least x^53 and at most the common base. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase)
open SpreadLinkChosenPrime (rank)

theorem frame_base_of_supply (r : Request) (t : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let x := cutoffCoordinate
    let b := cofinalBase r.movingInputs x (movingOrder t)
    let f := fullCount (num 18480) x
    [r.supplyGuard t] ⊢[PRAAx] le (num 9) b ⋏ le f b ⋏ le one f ⋏ le (succ (rank (nearRank x))) b := by
  intro x b
  rw [← query_modulus r]
  intro f
  let s := r.movingInputs
  let j := movingOrder t
  have src := r.supply_sources t
  have large := r.supply_large t
  have base := SpreadBesselCofinal.base s x j src.andE₁ src.andE₂ large
  have range := (clocks_of_supply r t hN).andE₁.andE₁
  have cap := SpreadMassCofinal.cutoff_bounds s x j src.andE₁.andE₁
    (le_trans (le_add_right _ _) large)
  have hx := le_trans (Common.one_le_succ (num 242)) cap.andE₁
  have w := base.andE₂.andE₂.andE₂
  exact .andI base.andE₁ (.andI (le_trans cap.andE₂ (le_trans (pw_le_pw_exp hx (by ipra_le!))
    (le_trans w.andE₁ w.andE₂))) (.andI range.andE₂.andE₂.andE₂.andE₁ range.andE₂.andE₁))

#print axioms frame_base_of_supply

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
