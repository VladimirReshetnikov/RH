import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadMassCofinal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeReserve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountCofinal

/-! # Reserve for the empty-row comparison

The far cutoff dominates both x^34 and the full number of places.
The existing ten-cutoff allowance thus pays for the dyadic factor,
the two archimedean errors and a final unit for rounding. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelPlaceCount (fullCount cofinal_count_bounds)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderAdmissibleSeparation (selected_scale_separation)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixed_place_ratio radix_room totalPlaceCount)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)
open TerminalRateAccount (demand schedule)
open TerminalRateClearing (denominator)

variable {Γ : List (Fm PTm 1)}

theorem norm_reserve (s : Inputs) (x t B p D r : PTm 1) (z : Chart)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B) :
    let o := data s x t B p
    let c := schedule s x t B p D r z
    let K := denominator s x t B
    let f := fullCount s.leftModulus x
    let T := fact o.far*levelPower f*fact c.horizon
    let β := budget K T o.lifts o.rank (TerminalAmountReserve.level s x t B)
    Γ ⊢[PRAAx] le one T ⋏ le one c.mesh ⋏ le (c.mesh*z.extent o) c.horizon ⋏
      le (num 5) (auxiliaryRank x) ⋏ le ((pw x (num 34)+num 8*f+one)*T) β := by
  intro o c K f T β
  have six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus := by
    rw [left]
    exact dvd_of_eq' (w := num 3080) (Common.succ_pos (num 5)) (by ipra_ring)
  have count := cofinal_count_bounds s x t large srcF.andE₁ six
  have hE : Γ ⊢[PRAAx] le one (levelPower f) :=
    Common.one_le_mul _ _ Common.one_le_two count.andE₁
  have ht : Γ ⊢[PRAAx] le one T := Common.one_le_mul _ _
    (Common.one_le_mul _ _ (factorial_positive o.far) hE) (factorial_positive c.horizon)
  have clocks := TerminalGainArchSharedClock.paid s x t D (succ (demand z o r K)) (z.extent o)
    srcF srcG large
  have hm : Γ ⊢[PRAAx] le one c.mesh :=
    le_trans (Common.one_le_succ _) clocks.andE₂.andE₂.andE₁
  have floor : Γ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  have caps := SpreadMassCofinal.cutoff_bounds s x t srcF.andE₁ floor
  have hx : Γ ⊢[PRAAx] le (num 5) x := le_trans (by ipra_le!) caps.andE₁
  have geom := TerminalGainArchRowReserve.geometry s x t B p srcF srcG large hB
  have hr : Γ ⊢[PRAAx] le (num 5) (auxiliaryRank x) := le_trans hx
    (le_trans (le_base_pw (Common.one_le_succ (num 4))) geom.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂)
  let W := (atNear s x t).geometry.scale
  have ratio := fixed_place_ratio s x t floor (radix_room s x t large)
  have sep := selected_scale_separation s x t (length o.places) (totalPlaceCount x) W B
    srcF srcG floor ratio.andE₁ (le_refl W) ratio.andE₂ hB
  have hi : Γ ⊢[PRAAx] le (pw x (num 46)) o.far :=
    le_trans (pw_le_pw_exp sep.andE₁ (by ipra_le!)) sep.andE₂.andE₁
  have small : Γ ⊢[PRAAx] le (pw x (num 34)) o.far :=
    le_trans (pw_le_pw_exp sep.andE₁ (by ipra_le!)) hi
  have places : Γ ⊢[PRAAx] le f o.far := le_trans caps.andE₂ hi
  have room : Γ ⊢[PRAAx] le (pw x (num 34)+num 8*f+one) (num 10*o.far) := by
    ipra_le! with [small,places,le_trans (pw_one_le sep.andE₁ _) hi]
  exact .andI ht (.andI hm (.andI clocks.andE₂.andE₂.andE₂ (.andI hr
    (le_trans (mul_le_mul_right T room)
      (inverse_reserve s x t B p T right srcF srcG large hB ht).andE₂.andE₁))))

#print axioms norm_reserve

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
