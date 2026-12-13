import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerLower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBesselScale

/-! The ordinary place count exceeds even the upper rank of the lifting interval. Thus the width required by the regular auxiliary probes cannot be charged to one copy of the source rank. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrdinaryRank

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount tower_le_full_count)
open SpreadNeighborSeries.Rank (width)
open SpreadBesselScale (sourceRank)
open PrimeRemainderAdmissibleRanks (nearRank auxiliaryRank admissible_rank_bounds)
open CyclotomicTower (ratio_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem place_floor (d x : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (six : Γ ⊢[PRAAx] dvd (num 6) d) (hx : Γ ⊢[PRAAx] le one x) :
    Γ ⊢[PRAAx] le (pw x (num 11)) (fullCount d x) :=
  le_trans (ratio_lower x hx) (tower_le_full_count d x hd six)

theorem short (d x : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (six : Γ ⊢[PRAAx] dvd (num 6) d) (hx : Γ ⊢[PRAAx] le (num 32) x) :
    Γ ⊢[PRAAx] lt (sourceRank x+nearRank x) (fullCount d x) := by
  have pos := le_trans (Common.one_le_succ (num 31)) hx
  have hm := (SpreadBesselScale.ranks x hx).andE₁
  have bound := (admissible_rank_bounds x pos).andE₂.andE₂.andE₂.andE₁
  have h5 : Γ ⊢[PRAAx] le x (pw x (num 5)) := le_base_pw (Γ := Γ) (a := x) (Common.one_le_succ (num 4))
  have h6 : Γ ⊢[PRAAx] le (pw x (num 5)*x) (pw x (num 11)) :=
    le_congr (pw_succ x (num 5)) (.eqRefl _) (pw_le_pw_exp pos (by ipra_le!))
  have gain := le_trans (mul_le_mul_left (pw x (num 5)) hx) h6
  have cost := Common.monus_le_self (Γ := Γ) (succ (auxiliaryRank x)) (nearRank x)
  refine le_trans ?_ (place_floor d x hd six pos)
  unfold sourceRank
  ipra_le sl cost + sl bound + sl hm + 29*sl h5 + sl gain + 28*sl hx + 894

theorem insufficient (d x : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (six : Γ ⊢[PRAAx] dvd (num 6) d) (hx : Γ ⊢[PRAAx] le (num 32) x) :
    Γ ⊢[PRAAx] neg (le (width (fullCount d x)) (succ (sourceRank x))) := by
  have small := short d x hd six hx
  have gap : Γ ⊢[PRAAx] lt (succ (sourceRank x)) (width (fullCount d x)) := by
    unfold width
    ipra_le! with [small]
  exact .impI (le_lt_absurd _ Prf.hyp0 gap.wk)

#print axioms place_floor
#print axioms short
#print axioms insufficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrdinaryRank
