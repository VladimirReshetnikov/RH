import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeDyadicSize
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeDyadic

/-! # Pay the dyadic norm from the scheduled period estimate

The chart that sets the mesh may include arbitrary extra digits.
Only the original chart enters the norm and the support bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.FlatRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs harmonicHorizon)
open PrimeRemainderPlaceWeights (offWeight)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open SignedGammaWindowSelection.Grid (scalarAt)
open SignedPrimeHeight (Scale atIndex at_index indexed)
open TerminalGainArchActualPrice (horizonDemand periodDemand)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)
open TerminalRateAccount (schedule demand)
open TerminalRateDirection (periodAt)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t B D r : PTm 1) (y : Chart)

theorem period_at_schedule
    (left : s.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s x)) :
    let p := level s x t D
    let o := data s x t B p
    let c := schedule s x t B p D r y
    let E := levelPower (fullCount s.leftModulus x)
    Γ ⊢[PRAAx] le (periodAt s x t D c.mesh c.horizon)
      (num 30*E*logNum c.mesh (fact c.horizon) o.base) := by
  intro p o c E
  let H := harmonicHorizon (atNear s x t)
  have principal : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x := le_trans (le_add_right _ _) large
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) principal
  have orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus := by
    rw [left]
    exact dvd_self' (Common.succ_pos (num 18479))
  have cert := TerminalRateSelected.selected s x t B D sources.andE₁ sources.andE₂ large orig div
    bounds.andE₁ bounds.andE₂
  let A := demand y o r (TerminalRateClearing.denominator s x t B)
  have clock := TerminalGainArchSharedClock.paid s x t D (succ A) (y.extent o)
    sources.andE₁ sources.andE₂ places
  let M := c.mesh
  let L := c.horizon
  have hM : Γ ⊢[PRAAx] le one M := le_trans (Common.one_le_succ A) clock.andE₂.andE₂.andE₁
  have horizon : Γ ⊢[PRAAx] le (M*horizonDemand s x t D) L := clock.andE₂.andE₁
  have leL (T : PTm 1) (hT : Γ ⊢[PRAAx] le T (horizonDemand s x t D)) : Γ ⊢[PRAAx] le (M*T) L :=
    le_trans (mul_le_mul_left M hT) horizon
  have hPeriod := leL (periodDemand s x t) (by ipra_le! using [horizonDemand])
  have hH : Γ ⊢[PRAAx] le H L := le_trans
    (le_congr (one_mul H) (.eqRefl _) (mul_le_mul_right H hM)) (leL H (by ipra_le! using [H,horizonDemand]))
  have price := TerminalGainArchCofinalPeriod.at_level s x t B D M L sources.andE₁ sources.andE₂
    principal orig hB hM bounds.andE₂ cert.andE₁ hH hPeriod
  exact le_trans (le_trans (le_add_left _ _) (le_add_right _ _)) price.andE₂.andE₂

theorem scheduled_size_and_tests (z : Chart) (q p : PTm 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s x))
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let l := level s x t D
    let o := data s x t B l
    let c := schedule s x t B l D r y
    let E := levelPower (fullCount s.leftModulus x)
    let S := scale o z (TerminalRateClearing.denominator s x t B) E c.mesh c.horizon
    let u := length o.places
    let b := o.base
    let w := offWeight x o.far b
    let Y := fact o.far
    let V := periodAt s x t D c.mesh c.horizon
    let d := dyadicRows s x q p S u b w Y c.mesh c.horizon V E
    let A := d.input s x q p b w z.clearing
    let Λ := indexed (indexed Γ o.lifts) (atIndex (quo o.rank two))
    Λ ⊢[PRAAx] le (A.size (A.flat s x q p)) (sizeLimit s x q p u b w) ⋏
      A.supportedTests s x q p S u b w Y c.mesh c.horizon V E
        (two*(S.index.index.U*S.index.index.F)) := by
  intro l o c E S u b w Y V d A Λ
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_trans (le_add_right _ _) (le_add_right _ _)) large
  have ht : Γ ⊢[PRAAx] le one (S.U*S.F) :=
    (norm_reserve s x t B l D r y left right sources.andE₁ sources.andE₂ places hB).andE₁
  have hv := period_at_schedule s x t B D r y left sources large div hB bounds
  have hk := digits_le s x u b w o.lifts S Y c.mesh c.horizon V E rfl rfl ht hv
  have hi : Λ ⊢[PRAAx] le (atIndex (jetDigits s x S u b w Y c.mesh c.horizon V E))
      (atIndex (digitLimit s x u b w)) := by
    simpa only [Λ,atIndex,scalarAt,subst_le] using at_index (atIndex (quo o.rank two)) hk
  have pair : Λ ⊢[PRAAx] le two (idx q) ⋏ le two (idx p) := by
    simpa only [Λ,idx,atIndex,scalarAt,Fm.subst_and,subst_le,two,one,PTm.subst_succ,
      PTm.subst_zero] using at_index (atIndex (quo o.rank two)) (at_index o.lifts (.andI hq hp))
  have ti : Λ ⊢[PRAAx] le one (S.index.index.U*S.index.index.F) := by
    simpa only [Λ,Scale.index,atIndex,scalarAt,subst_le,PTm.subst_mul,one,PTm.subst_succ,
      PTm.subst_zero] using at_index (atIndex (quo o.rank two)) (at_index o.lifts ht)
  have hn : Γ ⊢[PRAAx] lt two (z.extent o) := by
    have den := RationalNormalForm.denominator_positive (Γ := Γ) z.q
    ipra_le! with [den] using [Chart.extent,TerminalSourceCredit.count,TerminalNewtonSource.extra]
  change Γ ⊢[PRAAx] lt two S.N at hn
  have ni : Λ ⊢[PRAAx] lt two S.index.index.N := by
    simpa only [Λ,Scale.index,atIndex,scalarAt,subst_lt,two,one,PTm.subst_succ,
      PTm.subst_zero] using at_index (atIndex (quo o.rank two)) (at_index o.lifts hn)
  exact .andI (size_le s x q p u b w S Y c.mesh c.horizon V E pair.andE₁ pair.andE₂ hi)
    (d.supported_tested s x q p S u b w Y c.mesh c.horizon V E pair.andE₁ pair.andE₂ ti
      (dyadic_comparison s x q p S u b w Y c.mesh c.horizon V E pair.andE₁ pair.andE₂ ti ni))

#print axioms period_at_schedule
#print axioms scheduled_size_and_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.FlatRows
