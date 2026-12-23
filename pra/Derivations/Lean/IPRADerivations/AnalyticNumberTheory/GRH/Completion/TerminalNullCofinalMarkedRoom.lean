import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageMarkedThreshold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCofinalStagePrice

/-! # The two additional size bounds for a supported stage

The previous levels cost at most N³ columns. Multiplication by N
and two copies of the lift count still fits the sixth power of N. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource

open_ipra
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (cutoffFloor cofinal_guards)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixed_scale_separation)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadBesselScale (halfGap)
open TerminalNullChoice.Stage (rankIncrement stage_sizes stage_offsets)

variable {Γ : List (Fm PTm 1)}

theorem cofinal_marked_room (s : Inputs) (x t B P j : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B)
    (hj : Γ ⊢[PRAAx] lt j (data s x t B P).lifts) :
    Γ ⊢[PRAAx] (data s x t B P).markedRoom (rankIncrement x) j (halfGap x) := by
  let z := data s x t B P
  let N := z.far
  let L := z.lifts
  have floor : Γ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  ipra_rcases cofinal_guards s x t floor as ⟨_,_,_,_,near,wide,_⟩
  have hx : Γ ⊢[PRAAx] le (num 16) x :=
    le_trans (le_trans (by ipra_le!) wide)
      (le_trans (le_base_pw (Common.one_le_succ (num 2499))) near)
  ipra_rcases fixed_scale_separation s x t B srcF srcG large hB as ⟨pos,far,scale,_⟩
  have far48 : Γ ⊢[PRAAx] le (pw x (num 48)) N :=
    le_trans (pw_le_pw_exp pos (by ipra_le!)) far
  ipra_rcases stage_sizes hx far48 hj as ⟨_,_,_,half,rank,gap⟩
  have small : Γ ⊢[PRAAx] le L x :=
    le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ Common.one_le_two)) half
  have xN : Γ ⊢[PRAAx] le x N := le_trans (le_base_pw (Common.one_le_succ (num 47))) far48
  have lifts := le_trans small xN
  have off := (stage_offsets rank (le_trans (le_of_lt hj) lifts) gap
    (le_trans (by ipra_le!) (le_trans hx xN))).andE₁
  have cube := Common.mul_le_mul (Common.mul_le_mul small small) small
  have cost := Common.mul_le_mul (Common.mul_le_mul (mul_le_mul_left N lifts) lifts) off
  refine .andI (le_trans cube (le_trans (by ipra_pow_le with [pos]) far48)) ?_
  have six : Γ ⊢[PRAAx] le (pw N (num 6)) z.base :=
    le_trans (pw_le_pw_exp (le_trans pos xN) (by ipra_le!)) scale
  exact le_trans cost (le_trans (le_congr (by ipra_pow_eq) (.eqRefl _) six)
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right z.base pos)))

#print axioms cofinal_marked_room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource
