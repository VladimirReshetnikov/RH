import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceStageSizes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStagePriceBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.FinalLevelPlaceCount
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainCofinalLogLevel

/-! # Stage estimates for the cofinal determinant source

The same cutoff and mesh work at every lift. The price inequalities
are independent of the choice of nonsplit prime and the row data. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource

open_ipra
open FinalLevelPlaceCount (full_count_eq)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (cutoffFloor cofinal_guards)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixed_conductor fixed_scale_separation)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadBesselScale (halfGap)
open TerminalNullChoice.Stage (rankIncrement stage_sizes offset_costs baseShift)
open TerminalOriginalPrimeExponent.SourceData (stagePriceBounds)

variable {Γ : List (Fm PTm 1)}

theorem cofinal_stage_price (s : Inputs) (x t B P j : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (hj : Γ ⊢[PRAAx] lt j (data s x t B P).lifts) :
    let z := data s x t B P
    let h := rankIncrement x
    let g := halfGap x
    Γ ⊢[PRAAx] lt one z.rank ⋏ le one h ⋏ le (baseShift z.rank h) (succ two*g) ⋏
      z.stagePriceBounds h j g := by
  intro z h g
  have floor : Γ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  ipra_rcases cofinal_guards s x t floor as ⟨_,_,_,_,near,wide,_⟩
  have hx : Γ ⊢[PRAAx] le (num 16) x :=
    le_trans (le_trans (by ipra_le!) wide)
      (le_trans (le_base_pw (Common.one_le_succ (num 2499))) near)
  ipra_rcases fixed_scale_separation s x t B srcF srcG large hB as ⟨pos,far,scale,_⟩
  have xN : Γ ⊢[PRAAx] le x z.far := le_trans (le_base_pw (Common.one_le_succ (num 999999))) far
  have hN := le_trans hx xN
  have paid : Γ ⊢[PRAAx] le (pw z.far (num 13)) z.base :=
    le_trans (pw_le_pw_exp (le_trans pos xN) (by ipra_le!)) scale
  have far48 : Γ ⊢[PRAAx] le (pw x (num 48)) z.far :=
    le_trans (pw_le_pw_exp pos (by ipra_le!)) far
  ipra_rcases stage_sizes hx far48 hj as ⟨start,step,room,half,rank,gap⟩
  have lifts : Γ ⊢[PRAAx] le z.lifts z.far :=
    le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ Common.one_le_two))
      (le_trans half xN)
  have cost := offset_costs rank (le_trans (le_of_lt hj) lifts) gap
    (le_trans (by ipra_le!) hN)
    (le_trans (pw_le_pw_exp (le_trans pos xN) (by ipra_le!)) paid)
    (le_trans (by ipra_le!) hx) half lifts
  ipra_rcases fixed_conductor s x t srcF srcG large as ⟨hD,sites⟩
  have log := base_log_lower B z.conductor z.far hB hD (le_trans (by ipra_le!) hN)
  refine .andI start (.andI step (.andI room ?_))
  unfold stagePriceBounds
  ipra_split!
  · exact srcF.andE₁
  · exact TerminalGainConductorUnits.divides_conductor s.leftModulus x srcF.andE₁
  · exact full_count_eq s.leftModulus x srcF.andE₁ six
  · exact le_trans (Common.one_le_succ j) hj
  · exact lifts
  · exact log.andE₁
  · exact le_trans (by ipra_le!) hN
  · exact sites
  · exact rank
  · exact paid
  · exact .eqRefl _
  · exact (cofinal_log_level s x t B P srcF srcG large hB).andE₂
  · exact cost.andE₁
  · exact cost.andE₂.andE₁

#print axioms cofinal_stage_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource
