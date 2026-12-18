import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBesselCofinal
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadDualVolume
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLevelScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrdinaryRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelTotient
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionSupplyEndpoint

/-! # Enough places for the split Bessel rank estimate

The two bit lengths cost at most one more power of the near
cutoff than the square of the auxiliary rank. This puts their
product with the rank factors below the binary part of the tower. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open PrimeRemainderAdmissibleMultiple (weight_base_window base_exponent_upper)
open PrimeRemainderAdmissibleRanks (nearRank auxiliaryRank admissible_rank_bounds)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cofinal_guards)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase cofinal_cutoff_bounds)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open FinalLevelPlaceCount (fullCount)
open SpreadBesselScale (sourceRank)
open SpreadDualVolume (dimension)
open SpreadLevelScale (coefficient)
open SpreadLinkChosenPrime (rank near_rank)
open SpreadSplit.Labels.PrimeFactors (bits block)

namespace SpreadSplit.Bessel

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem dimension_auxiliary (x : PTm n) (hx : Γ ⊢[PRAAx] le (num 32) x) :
    Γ ⊢[PRAAx] dimension (rank (nearRank x)) (sourceRank x) ≐ auxiliaryRank x := by
  have hm := (SpreadBesselScale.ranks x hx).andE₁
  have lo := (admissible_rank_bounds x (le_trans (Common.one_le_succ (num 31)) hx)).andE₂.andE₂.andE₁
  have fit := le_trans hm (le_trans (le_base_pw (Common.one_le_succ (num 4))) lo)
  have eq := eq_add_of_le (le_trans fit (le_succ_self _))
  have e := near_rank x (le_trans (by ipra_le!) hx)
  unfold SpreadLinkRatio.lifts at e
  unfold dimension sourceRank
  exact le_antisymm (by ipra_le! with [eq,e]) (by ipra_le! with [eq,e])

private theorem bits_upper {a b y : PTm n}
    (ha : Γ ⊢[PRAAx] le (num 62501) a)
    (hb : Γ ⊢[PRAAx] le b (pw two (pw a (num 25))))
    (hy : Γ ⊢[PRAAx] le y (pw b (num 11))) :
    Γ ⊢[PRAAx] le (bits y) (pw a (num 26)) := by
  have high := le_trans hy (le_congr (.eqRefl _) (pw_pow two (pw a (num 25)) (num 11))
    (pw_le_pw (num 11) hb))
  have bound := blog_le_of_le_pw high
  have pos := pw_one_le (le_trans (Common.one_le_succ (num 62500)) ha) (num 25)
  have top := mul_le_mul_left (pw a (num 25)) ha
  unfold bits
  refine le_congr (.eqRefl _) (pw_succ a (num 25)).eqSymm ?_
  ipra_le! with [pos,top,bound]

private theorem block_upper {p N V a x : PTm n}
    (ha : Γ ⊢[PRAAx] le (num 62501) a)
    (ax : Γ ⊢[PRAAx] le (pw a (num 2500)) x)
    (hn : Γ ⊢[PRAAx] le N (num 3*pw x (num 5)))
    (hp : Γ ⊢[PRAAx] le (bits p) (pw a (num 26)))
    (hv : Γ ⊢[PRAAx] le (bits V) (pw a (num 26))) :
    Γ ⊢[PRAAx] le (block p N*bits V) (pw x (num 11)) := by
  let H := pw a (num 26)
  let R := pw x (num 5)
  have aa := le_trans (Common.one_le_succ (num 62500)) ha
  have hx := le_trans (pw_one_le aa _) ax
  have pos : Γ ⊢[PRAAx] le one (H*R) :=
    Common.one_le_mul H R (pw_one_le aa _) (pw_one_le hx _)
  have mid : Γ ⊢[PRAAx] le (bits p*N+one) (num 4*H*R) := by
    ipra_le! with [Common.mul_le_mul hp hn,pos]
  have cap : Γ ⊢[PRAAx] le (num 24*H*H) x := by
    unfold H
    exact le_trans (by ipra_pow_le with [ha]) ax
  unfold block
  have step := Common.mul_le_mul (Common.mul_le_mul (mul_le_mul_left two mid) hn) hv
  exact le_trans step (le_congr (by unfold H R; ipra_ring) (by unfold R; ipra_pow_eq)
    (mul_le_mul_right (R*R) cap))

theorem places {Δ : List (Fm PTm 1)} (s : Inputs) (x t p d : PTm 1)
    (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hd : Δ ⊢[PRAAx] le one d) (six : Δ ⊢[PRAAx] dvd (num 6) d)
    (hp : Δ ⊢[PRAAx] le p (pw (cofinalBase s x t) (num 11))) :
    let N := dimension (rank (nearRank x)) (sourceRank x)
    let K := coefficient (cofinalBase s x t)
    Δ ⊢[PRAAx] le (block p N*bits (K*K)) (fullCount d x) := by
  intro N K
  let a := (atNear s x t).geometry.scale
  let b := cofinalBase s x t
  have base := SpreadBesselCofinal.base s x t srcF srcG large
  have hx := base.andE₂.andE₂.andE₁
  have xp := le_trans (Common.one_le_succ (num 31)) hx
  have hn := le_congr (dimension_auxiliary x hx).eqSymm (.eqRefl _)
    (admissible_rank_bounds x xp).andE₂.andE₂.andE₂.andE₁
  ipra_rcases cofinal_cutoff_bounds s x t srcF srcG large as ⟨ha,hq,hqN,_,high⟩
  have window := weight_base_window _ _ hq (le_trans hq hqN) hqN
  have hb : Δ ⊢[PRAAx] le b (pw two (pw a (num 25))) :=
    le_trans (le_of_lt window.andE₂.andE₂)
      (pw_le_pw_exp Common.one_le_two (base_exponent_upper _ _ ha high))
  have hk : Δ ⊢[PRAAx] le (K*K) (pw b (num 11)) := by
    unfold K coefficient
    ipra_pow_le with [base.andE₁]
  have ax := (cofinal_guards s x t (le_trans (le_add_right _ _) large)).andE₂.andE₂.andE₂.andE₂.andE₁
  exact le_trans (block_upper ha ax hn (bits_upper ha hb hp) (bits_upper ha hb hk))
    (SpreadNeighborOrdinaryRank.place_floor d x hd six xp)

#print axioms dimension_auxiliary
#print axioms places

end SpreadSplit.Bessel

namespace OrdinaryInvolutionBounded

open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)

theorem places_of_supply (r : Request) (t : PTm 1) {p : PTm 1}
    (hp : [r.supplyGuard t] ⊢[PRAAx] le p (pw (cofinalBase r.movingInputs cutoffCoordinate
      (movingOrder t)) (num 11))) :
    let x := cutoffCoordinate
    let N := dimension (rank (nearRank x)) (sourceRank x)
    let K := coefficient (cofinalBase r.movingInputs x (movingOrder t))
    [r.supplyGuard t] ⊢[PRAAx] le (block p N*bits (K*K)) (fullCount (num 18480) x) := by
  have src := r.supply_sources t
  have six : [r.supplyGuard t] ⊢[PRAAx] dvd (num 6) (num 18480) :=
    dvd_of_eq' (Common.succ_pos (num 5)) (show _ ⊢[PRAAx] num 18480 ≐ num 6*num 3080 by ipra_ring)
  exact SpreadSplit.Bessel.places _ _ _ _ _ src.andE₁ src.andE₂ (r.supply_large t)
    (Common.one_le_succ (num 18479)) six hp

#print axioms places_of_supply

end OrdinaryInvolutionBounded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
