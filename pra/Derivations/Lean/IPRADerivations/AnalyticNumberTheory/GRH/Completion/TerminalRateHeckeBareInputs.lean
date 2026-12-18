import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeAggregateInputs

/-! # Aggregate input for the single weighted comparison

Only the signed rows and the prices of the rational multiplier enter
the estimate. A precision reserve changes the common schedule but does
not add any signed charge. The default choice needs no extra reserve. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.AggregateInputs

open_ipra
open LeanProofs.IPRA.Analysis.RationalFinitePart (family finiteRow)
open LeanProofs.IPRA.Analysis.RationalLogarithmRate (scalarFactors)
open LeanProofs.IPRA.Analysis.Products (fact)
open SignedPrimeHeight (Family)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)
open TerminalRateAccount (schedule)
open TerminalRateClearing (denominator)
open TerminalRateDirection (amount)

variable {Γ : List (Fm PTm 1)} (d : AggregateInputs)

/-- The per-pair comparison fields are unused by the aggregate theorem. -/
def bareAt (N K Z : PTm 1) : ReservedParts :=
  let f : Family := ⟨⟨zero,zero⟩,⟨zero,zero⟩,one⟩
  let a : Parts := ⟨ZT.ofNat zero,⟨zero,zero⟩,⟨f,f,f,f,f⟩⟩
  ⟨a,finiteRow d.M d.u N K,d.rows,Z⟩

def bare (N K : PTm 1) := d.bareAt N K zero

theorem bare_log (m N K : PTm 1) (hd : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] scalarFactors (family d.M) (d.bare N K).cost m (pairT N d.u) K (var 0) :=
  d.log m N K hd

def weightedClock (s : Inputs) (t B D v : PTm 1) (z : Chart) (M L N : PTm 1) :=
  let x := cutoffCoordinate
  let o := data s x t B (level s x t D)
  let K := denominator s x t B
  let E := levelPower (fullCount s.leftModulus x)
  let T := fact o.far*E*fact L
  let V := scale o z K E M L
  let β := budget K T o.lifts o.rank (TerminalAmountReserve.level s x t B)
  let Δ := amount s x t B D M L
  let h := lift T o.placeCount o.lifts o.base o.far (auxiliaryRank x) o.rank β Δ
  weightedLifts V o.lifts v T (finiteRow d.M d.u N K) d.rows h

theorem weighted_at (s : Inputs) (t B D r v : PTm 1) (z : Chart) (N Z : PTm 1) :
    let x := cutoffCoordinate
    let p := level s x t D
    let o := data s x t B p
    let K := denominator s x t B
    let I := d.bareAt N K Z
    let y := reserveChart z (d.models.extra s t B o z v I)
    let c := schedule s x t B p D r y
    d.models.weighted s t B D r z v I = d.weightedClock s t B D v z c.mesh c.horizon N :=
  rfl

#print axioms bare_log
#print axioms weighted_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.AggregateInputs
