import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDimension
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCofinalModulus
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryClocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadMassCofinal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrdinaryRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselCoefficient

/-! # The level inequality for either ordinary window prime

Use the margin between the 46th and 53rd powers of the cutoff to
pay for the place count. The level parameter may be as large as the
cofinal base. The lower endpoint of either window then suffices. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open FinalLevelPlaceCount (fullCount)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadBesselScale (sourceRank)
open SpreadDualVolume (dimension)
open SpreadLevelScale (coefficient)
open SpreadLinkChosenPrime (rank near_rank)

namespace SpreadSplit.Bessel

theorem level_cost {n : ℕ} {Γ : List (Fm PTm n)} {p b f d M : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (hm : Γ ⊢[PRAAx] le M b)
    (hf : Γ ⊢[PRAAx] le (num 16*f) b) (hd : Γ ⊢[PRAAx] le d b)
    (lo : Γ ⊢[PRAAx] le (pw b (num 10)) p) :
    Γ ⊢[PRAAx] le (coefficient b*coefficient b*f*(one+M+two*d)) p := by
  have span : Γ ⊢[PRAAx] le (one+M+two*d) (num 4*b) := by ipra_le! with [hb,hm,hd]
  have h := Common.mul_le_mul hf span
  have cost : Γ ⊢[PRAAx] le (num 4*f*(one+M+two*d)) (b*b) := by
    apply Common.mul_cancel_le (Common.one_le_succ (num 3))
    exact le_congr (by ipra_ring) (by ipra_ring) h
  exact le_trans (le_congr (by unfold coefficient; ipra_pow_eq) (by ipra_pow_eq)
    (mul_le_mul_left (pw b (num 8)) cost)) lo

theorem cofinal_level_sizes {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus) :
    let b := cofinalBase s x t
    let d := dimension (SpreadLinkChosenPrime.rank (nearRank x)) (sourceRank x)
    let f := fullCount s.leftModulus x
    Γ ⊢[PRAAx] le one b ⋏ le two d ⋏ le (num 16*f) b ⋏ le d f := by
  intro b d f
  have hq : Γ ⊢[PRAAx] le one s.leftModulus := srcF.andE₁
  ipra_rcases SpreadBesselCofinal.base s x t srcF srcG large as ⟨hb,_,hx,lo,hi⟩
  have bound := (SpreadMassCofinal.cutoff_bounds s x t hq (le_trans (le_add_right _ _) large)).andE₂
  have hp : Γ ⊢[PRAAx] le one x := le_trans (by ipra_le!) hx
  have extra : Γ ⊢[PRAAx] le (num 16) (pw x (num 7)) :=
    le_trans (le_trans (by ipra_le!) hx) (le_base_pw (Common.one_le_succ _))
  have places : Γ ⊢[PRAAx] le (num 16*f) b :=
    le_trans (le_congr (.eqRefl _) (by ipra_pow_eq) (Common.mul_le_mul extra bound)) (le_trans lo hi)
  have fit := SpreadNeighborOrdinaryRank.short s.leftModulus x hq six hx
  have eq := near_rank x (le_trans (by ipra_le!) hx)
  have hk := (SpreadBesselScale.ranks x hx).andE₂.andE₁
  refine .andI (le_trans (by ipra_le!) hb) (.andI ?_ (.andI places ?_))
  · unfold d dimension
    ipra_le! with [hk]
  · unfold d dimension
    unfold SpreadLinkRatio.lifts at eq
    ipra_le! with [eq,fit]

end SpreadSplit.Bessel

namespace OrdinaryInvolutionBounded

open PrimeRemainderAdmissibleRanks (fieldExponent)
open PrimeRemainderCofinalPrincipalLevel (root_modulus_bounds)
open SpreadSplit.Bessel (level_cost cofinal_level_sizes)

def rootModulus (s : PrimeRemainderPairedSourceConfiguration.Inputs) (x : PTm 1) :=
  pw (s.leftModulus*s.twist) (fieldExponent x+num 6)

theorem bessel_level_of_supply (r : Request) (t : PTm 1) {p : PTm 1}
    (lo : [r.supplyGuard t] ⊢[PRAAx] le (pw (cofinalBase r.movingInputs cutoffCoordinate
      (movingOrder t)) (num 10)) p) :
    let x := cutoffCoordinate
    let s := r.movingInputs
    let b := cofinalBase s x (movingOrder t)
    let M := rootModulus s x
    let d := dimension (rank (nearRank x)) (sourceRank x)
    let K := coefficient b
    let f := fullCount (num 18480) x
    [r.supplyGuard t] ⊢[PRAAx] le one b ⋏ le one M ⋏ le two d ⋏ le (K*K*f*(one+M+two*d)) p := by
  intro x s b M d K f
  have src := r.supply_sources t
  have six : [r.supplyGuard t] ⊢[PRAAx] dvd (num 6) r.movingInputs.leftModulus := by
    rw [query_modulus]
    exact dvd_of_eq' (Common.succ_pos (num 5)) (show _ ⊢[PRAAx] num 18480 ≐ num 6*num 3080 by ipra_ring)
  have sizes := cofinal_level_sizes _ _ _ src.andE₁ src.andE₂ (r.supply_large t) six
  have root := root_modulus_bounds s x (movingOrder t) src.andE₁ src.andE₂
    (le_trans (le_add_right _ _) Prf.hyp0.andE₂.andE₂)
  ipra_rcases sizes as ⟨hb,hd,hf,fit⟩
  rw [query_modulus r] at hf fit
  have db : [r.supplyGuard t] ⊢[PRAAx] le d b :=
    le_trans fit (le_trans (by ipra_le!) hf)
  exact .andI hb (.andI root.andE₁ (.andI hd (level_cost hb root.andE₂ hf db lo)))

#print axioms SpreadSplit.Bessel.level_cost
#print axioms SpreadSplit.Bessel.cofinal_level_sizes
#print axioms bessel_level_of_supply

end OrdinaryInvolutionBounded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
