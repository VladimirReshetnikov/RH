import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeBinaryPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeRowReserve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeRatioParts

/-! # Pricing the two integral denominators before choosing the mesh

Compute the unscaled budget Z once. The later scaled budget is at
least T·Z, so the projection can use c·Z binary digits. The two
multipliers together can use 2Z−1 digits. The reserved mesh covers
them even when the lift diagram has no net charge. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalLogarithmRate (under)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)
open SignedPrimeHeight (Family Scale atIndex at_index indexed binaryPrice digit_under
  indexed_binary_price multiplierPrice)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)
open TerminalRateAccount (schedule)
open TerminalRateClearing (denominator)
open private size from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchRowReserve
open private rank_bounds from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeBudget

variable {Γ : List (Fm PTm 1)}

def digits (s : Inputs) (x t B p : PTm 1) :=
  let o := data s x t B p
  budget (denominator s x t B) one o.lifts o.rank (TerminalAmountReserve.level s x t B)

theorem digits_paid (s : Inputs) (x t B p T : PTm 1)
    (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B) :
    let o := data s x t B p
    let Z := digits s x t B p
    let K := denominator s x t B
    Γ ⊢[PRAAx] le one Z ⋏ le (T*Z) (budget K T o.lifts o.rank (TerminalAmountReserve.level s x t B)) := by
  intro o Z K
  have pos := (inverse_reserve s x t B p one right srcF srcG large hB
    (le_refl _)).andE₂.andE₂.andE₁
  ipra_rcases TerminalGainArchRowReserve.geometry s x t B p srcF srcG large hB as
    ⟨hx,hr,hm,hk,_,_,_,high⟩
  have m := (size x o.lifts (auxiliaryRank x) o.rank hx hr hm hk).andE₁
  have k := (rank_bounds x o.lifts (auxiliaryRank x) hx m high).andE₁
  have hK := (TerminalRateClearing.exact_scale s x t B srcF srcG large hB).andE₁
  have hd : Γ ⊢[PRAAx] le one (K*o.lifts*o.rank) := Common.one_le_mul _ _
    (Common.one_le_mul _ _ hK (pw_one_le Common.one_le_two _)) k
  refine .andI (OrderTactics.one_le_of_mul_right pos) (le_budget hd ?_)
  have h := mul_le_mul_left T (budget_le K one o.lifts o.rank (TerminalAmountReserve.level s x t B) hd)
  change Γ ⊢[PRAAx] le (T*(K*o.lifts*o.rank*Z)) (T*(one*TerminalAmountReserve.level s x t B)) at h
  exact le_congr (by ipra_ring) (by ipra_ring) h

theorem dyadic_prices (s : Inputs) (x t B p D r v : PTm 1) (z : Chart)
    (A : ProductData) (G : Family) (j Q q Z₀ : PTm 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B)
    (degree : Γ ⊢[PRAAx] le one z.degree) (hp : Γ ⊢[PRAAx] le two p) :
    let o := data s x t B p
    let Z := digits s x t B p
    let y := jointChart z ((A.padRows (Z+Z₀)).table o v) G j
    let c := schedule s x t B p D r y
    let K := denominator s x t B
    let E := levelPower (fullCount s.leftModulus x)
    let T := fact o.far*E*fact c.horizon
    let S := scale o z K E c.mesh c.horizon
    let n := quo o.rank two
    let β := budget K T o.lifts o.rank (TerminalAmountReserve.level s x t B)
    let H := atIndex (pred (two*atIndex Z))
    let Δ := indexed Γ o.lifts
    let Λ := indexed Δ (atIndex n)
    (Δ ⊢[PRAAx] le one Q ⋏ le Q (pw two (S.index.c*atIndex Z))) →
    (Λ ⊢[PRAAx] binaryPrice S.index.index q H) →
    (Δ ⊢[PRAAx] under Q one (atIndex T) (ZT.ofNat (S.index.c*atIndex β))) ∧
    (Λ ⊢[PRAAx] multiplierPrice S.index.index q (atIndex (atIndex c.mesh))
      (atIndex (two*atIndex β)) (ZT.ofNat (S.index.index.U*S.index.index.F*H))) := by
  intro o Z y c K E T S n β H Δ Λ image pair
  have hK := (TerminalRateClearing.exact_scale s x t B srcF srcG large hB).andE₁
  have room := digits_paid s x t B p T right srcF srcG large hB
  have mesh := padded_mesh s x t B p D r v (Z+Z₀) z A G j hK degree hp
  have ht : Γ ⊢[PRAAx] le one T := (norm_reserve s x t B p D r y left right srcF srcG large hB).andE₁
  have pos : Δ ⊢[PRAAx] le one (atIndex T) := by
    simpa only [atIndex,scalarAt,subst_le,one,PTm.subst_succ,PTm.subst_zero] using at_index o.lifts ht
  have cap : Δ ⊢[PRAAx] le (atIndex T*atIndex Z) (atIndex β) := by
    have h : Γ ⊢[PRAAx] le (T*Z) β := room.andE₂
    simpa only [atIndex,scalarAt,subst_le,PTm.subst_mul] using at_index o.lifts h
  refine ⟨digit_under pos cap image,?_⟩
  have e : atIndex T = S.index.U*S.index.F := PTm.subst_mul _ _ _
  rw [e] at pos cap
  refine indexed_binary_price (atIndex n) pos ?_ ?_ cap pair
  · have h : Γ ⊢[PRAAx] le one Z := room.andE₁
    simpa only [atIndex,scalarAt,subst_le,one,PTm.subst_succ,PTm.subst_zero] using at_index o.lifts h
  · have h : Γ ⊢[PRAAx] le (two*Z) c.mesh := le_trans (mul_le_mul_left _ (le_add_right _ _)) mesh
    simpa only [atIndex,scalarAt,subst_le,PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero]
      using at_index o.lifts h

#print axioms digits_paid
#print axioms dyadic_prices

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
