import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeDiagrams
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeSlots

/-! # Two lists of algebraic ratios on a common chart

The chain and the auxiliary square use the same level primes. The
evaluation matrices, cleared valuations and slot counts may vary
between lists. The price contains no rationality hypothesis on the
individual ratios. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis.RationalLogarithmRate (scalarFactors)
open LeanProofs.IPRA.Analysis.RationalFinitePart (family)
open LeanProofs.IPRA.Analysis.RationalProductValues (regular)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalProductValues (pairedOrder)
open SignedPrimeHeight (Evaluation LiftComparison indexed)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase farCutoff)
open TerminalJoinNearBound (loss)
open TerminalRateExactFees (Arch)
open TerminalRateAccount (schedule)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open FinalLevelPlaceCount (fullCount cofinal_count_bounds)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalGainWeight (column)
open TerminalLocalHeight (Chart)
open TerminalOriginalGainTranspose (allUnits)
open TerminalRateClearing (denominator)
open TerminalRateDirection (amount jets)

variable {Γ : List (Fm PTm 1)}

structure HeckeSlots where
  count : PTm 1
  evaluation : Evaluation
  action : PTm 2
  exponents : PTm 2
  values : ZB

theorem joint_of_slots (s : Inputs) (x t B D r v q₁ q₂ : PTm 1) (z : Chart)
    (F H : HeckeSlots) (parts : Parts) (cost rows : ZB) (a : Arch) (U : LiftComparison)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s x))
    (hv : Γ ⊢[PRAAx] le one v) (degree : Γ ⊢[PRAAx] le one z.degree)
    (power : Γ ⊢[PRAAx] le one z.power)
    (hq : Γ ⊢[PRAAx] le two q₁) (hp : Γ ⊢[PRAAx] le two q₂)
    (qwin : Γ ⊢[PRAAx] le q₁ (pw (cofinalBase s x t) (num 11)))
    (pwin : Γ ⊢[PRAAx] le q₂ (pw (cofinalBase s x t) (num 11)))
    (norm : Γ ⊢[PRAAx] zle a.volume (ZT.ofNat zero) ⋏ zle a.gamma (ZT.ofNat zero)) :
    let p := level s x t D
    let o := data s x t B p
    let G := algebraicFamily s x t B z
    let A : ProductData := ⟨G,F.count,parts,cost,rows⟩
    let W := A.table o v
    let y := jointChart z W G H.count
    let c := schedule s x t B p D r y
    let K := denominator s x t B
    let E := levelPower (fullCount s.leftModulus x)
    let T := fact o.far*E*fact c.horizon
    let V := scale o z K E c.mesh c.horizon
    let k := o.rank
    let n := quo k two
    let β := budget K T o.lifts k (TerminalAmountReserve.level s x t B)
    let J := fact o.far*jets s x t B D c.mesh c.horizon
    let P := E*allUnits o (column c.mesh c.horizon) o.far (var 0)
    let Δ := amount s x t B D c.mesh c.horizon
    let b := TerminalRateExactFees.budget a y o K c.mesh c.horizon
    (Γ ⊢[PRAAx] le F.count (pairs o.lifts (auxiliaryRank x))) →
    (Γ ⊢[PRAAx] le H.count (pairs o.lifts (auxiliaryRank x))) →
    (indexed Γ o.lifts ⊢[PRAAx] parts.tests V cost rows T o.placeCount o.lifts o.base o.far
      (auxiliaryRank x) β n J P v) →
    (Γ ⊢[PRAAx] scalarFactors (family U.L.factor) cost o.lifts (pairT (z.extent o) U.u) K (var 0)) →
    (Γ ⊢[PRAAx] regular U.L.factor o.lifts U.u) →
    (Γ ⊢[PRAAx] U.matrices (volumeRow z) rows v o.lifts z.clearing (z.extent o)
      (F.evaluation.chainSlots F.action F.exponents F.values U.X U.Y q₁ q₂ o.lifts F.count z.clearing)) →
    (Γ ⊢[PRAAx] H.evaluation.squareSlots H.action H.exponents (gammaRow z) H.values
      q₁ q₂ H.count z.clearing (z.extent o)) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat T*b.volume+ZT.ofNat (K*v*o.lifts*k*Δ))
      (ZT.ofNat (T*v*(TerminalAmountReserve.level s x t B+loss s x t B))) ⋏
      zle b.gamma (ZT.ofNat (TerminalAmountReserve.level s x t B))) := by
  intro p o G A W y c K E T V k n β J P Δ b fsize hsize lifted lift live places square
  have high : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have first := slot_inputs s x t B p E c.mesh c.horizon F.count q₁ q₂ z U.ratios
    srcF srcG high hB hq hp qwin pwin fsize
  have second := slot_inputs s x t B p E c.mesh c.horizon H.count q₁ q₂ z U.ratios
    srcF srcG high hB hq hp qwin pwin hsize
  let R := U.withOrders q₁ q₂
  let g := (U.ratios.fixed (pairedOrder q₁ q₂ (num 4))).auxiliary H.count
  have chain := U.chain_of_slots (K := K) (J := monus (farCutoff s x t) two)
    F.evaluation F.action F.exponents first.andE₂.andE₁ places
  have aux := H.evaluation.local_of_slots H.action H.exponents U.ratios K
    (monus (farCutoff s x t) two) hq hp square
  exact joint_of_local s x t B D r v z A a R G H.count g left right srcF srcG large div hB
    bounds hv degree power norm first.andE₁ lifted first.andE₂.andE₁ first.andE₂.andE₂ lift
    live chain second.andE₁ second.andE₂.andE₁ second.andE₂.andE₂ aux

#print axioms joint_of_slots

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
