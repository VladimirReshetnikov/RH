import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryMomentClocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryMomentSpace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFrameBudgets

/-! # One set of numerical estimates for both tables of local calculations -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 18500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalSymmetricFactorization (symmetric positivePivots)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (fact_pos)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase)
open SpreadBesselScale (sourceRank)
open SpreadLinkRatio (scale)
open SpreadNeighborQuarter (Charts)

theorem moment_ready_of_supply (r : Request) (t : PTm 1) (c : Charts)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) (R m L B C mult H : PTm 1) :
    let s := r.movingInputs
    let x := cutoffCoordinate
    let j := movingOrder t
    let f := fullCount s.leftModulus x
    let b := cofinalBase s x j
    let k := sourceRank x
    let step := dimensionStep s j c R m L B C
    let a := momentParameters r t R m L B C mult
    [r.supplyGuard t] ⊢[PRAAx] step.geometry ⟶ step.counts ⟶
      symmetric H m ⟶ positivePivots H m ⟶ le one mult ⟶ le one L ⟶
      le (mult*C) a.identityAmount ⟶ le C (pw (k+x*b) (k*f)) ⟶ a.ready H := by
  intro s x j f b k step a
  have clocks := moment_clocks_of_supply r t hN R m L B C mult
  have budget := frame_budgets_of_supply r t c hN R m L B C
  have space := moment_space_of_supply r t c hN R m L B C
  have priced := frame_bound_of_supply r t hN B m C
  have price := coordinate_price_of_supply r t C zero
  have relaxed : [r.supplyGuard t] ⊢[PRAAx] le C (scale k f C * pw b zero) := by
    unfold scale
    ipra_rw [pw_zero,Common.mul_one_right]
    exact le_congr (Common.mul_one_right _) (.eqRefl _)
      (mul_le_mul_left _ (pw_one_le (Common.one_le_of_pos (fact_pos _)) _))
  ipra_enter [geom,card,sh,ph,hp,hl,count,coord] with [clocks,budget,space,priced,price,relaxed]
  have dim := le_trans relaxed ((price.impE coord).impE (by ipra_le!))
  exact .andI sh (.andI ph (.andI clocks (.andI ((budget.impE geom).impE card)
    (.andI card.andE₁ (.andI hp (.andI hl (.andI count (.andI dim
      (.andI ((space.impE geom).impE card) (priced.impE coord).andE₂)))))))))

#print axioms moment_ready_of_supply

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
