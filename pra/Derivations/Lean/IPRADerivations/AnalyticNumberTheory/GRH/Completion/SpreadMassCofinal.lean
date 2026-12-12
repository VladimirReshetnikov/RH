import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBesselCofinal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadMassEuler
import IPRADerivations.AnalyticNumberTheory.Sieve.Weights.SieveWeightFacts

/-! The smallest number of variables k+1 already gives the local
density allowance at every rank of the selected interval. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassCofinal

open_ipra
open LeanProofs.IPRA.Foundations.DyadicGain (amplitude_absorb)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleConductor (conductor_power)
open PrimeRemainderAdmissibleRanks (nearRank admissible_rank_bounds)
open PrimeRemainderCofinalNearScale (atNear cofinal_guards cutoffFloor)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadBesselScale (sourceRank)
open SpreadMassEuler (factors product)

variable {Γ : List (Fm PTm 1)}

theorem places (s : Inputs) (x t : PTm 1)
    (hq : Γ ⊢[PRAAx] le one s.leftModulus) (large : Γ ⊢[PRAAx] le (cutoffFloor s t) x) :
    Γ ⊢[PRAAx] le (fullCount s.leftModulus x) (pw two (pred (sourceRank x))) := by
  let a := (atNear s x t).geometry.scale
  ipra_rcases cofinal_guards s x t large as ⟨_,_,_,qa,ax,ha,_⟩
  have ap : Γ ⊢[PRAAx] le one a := le_trans (Common.one_le_succ (num 62500)) ha
  have low := le_trans ha (le_trans (le_base_pw (Common.one_le_succ (num 2499))) ax)
  have qx := le_trans qa (le_trans (pw_le_pw_exp ap (by ipra_le! :
    Γ ⊢[PRAAx] le (num 6) (num 2500))) ax)
  have radius := conductor_power _ x hq qx (le_trans (by ipra_le!) low)
  have phi := SieveWeightFacts.phi_le (Common.pos_of_one_le radius.andE₁)
  have count := le_trans phi radius.andE₂
  have hx : Γ ⊢[PRAAx] le (num 32) x := le_trans (by ipra_le!) low
  have oneX := le_trans (Common.one_le_succ (num 31)) hx
  have ranks := SpreadBesselScale.ranks x hx
  have wide := ranks.andE₂.andE₂.andE₁
  have sq := (admissible_rank_bounds x oneX).andE₁
  have kpos := Common.pos_of_one_le ranks.andE₂.andE₁
  have exponent : Γ ⊢[PRAAx] le (x*num 46) (pred (sourceRank x)) := by
    unfold SpreadLinkRatio.wide at wide
    ipra_le! with [wide,sq,kpos,oneX]
  exact le_trans count (le_trans
    (le_congr (.eqRefl _) (pw_pow two x (num 46)) (pw_le_pw (num 46) (amplitude_absorb x)))
    (pw_le_pw_exp Common.one_le_two exponent))

theorem half (u v : PTm 2) (s : Inputs) (x t L z : PTm 1)
    (hq : Γ ⊢[PRAAx] le one s.leftModulus) (large : Γ ⊢[PRAAx] le (cutoffFloor s t) x)
    (h : Γ ⊢[PRAAx] factors u v (fullCount s.leftModulus x) (pred (sourceRank x)) L z) :
    let f := fullCount s.leftModulus x
    Γ ⊢[PRAAx] le one (product u f L z) ⋏ le (product v f L z) (two*product u f L z) :=
  SpreadMassEuler.half _ _ _ _ _ _ (places s x t hq large) h

#print axioms half

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassCofinal
