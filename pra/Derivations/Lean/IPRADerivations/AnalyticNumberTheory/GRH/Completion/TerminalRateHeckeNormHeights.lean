import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeNormModels

/-! # Both height estimates on the chart of the field norms

The schedule charges a padded table. The local operators and their
pairings are tested on the original rows. The window and source bounds
supply the requisite length of the lift chain. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis.RationalLogarithmRate (scalarFactors regular_of_scalarFactors)
open LeanProofs.IPRA.Analysis.RationalFinitePart (family factors_of_integral)
open LeanProofs.IPRA.Analysis.RationalProductValues (regular)
open LeanProofs.IPRA.Analysis.RationalLiftCompression (Lift)
open SpreadRamifiedIndex (normChart lifts_large)
open NearRowsCofinal (cutoffCoordinate)
open TerminalCorrectedGram (Data)
open TerminalOriginalPrimeExponent (SourceData)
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


structure ReservedParts where
  parts : Parts
  cost : ZB
  rows : ZB
  reserve : PTm 1

namespace NormModels

variable (d : NormModels) (s : Inputs) (t B D r : PTm 1)

def inverse (z : Chart) (I : ReservedParts) : ProductData :=
  ⟨algebraicFamily s cutoffCoordinate t B z,d.F.count,I.parts,I.cost,I.rows⟩

def extra (o : SourceData) (z : Chart) (v : PTm 1) (I : ReservedParts) :=
  let A := d.inverse s t B z I
  (A.padRows I.reserve).table o v + gammaError z A.scalar d.H.count

def prices (z : Chart) (v : PTm 1) (I : ReservedParts) :=
  let x := cutoffCoordinate
  let p := level s x t D
  let o := data s x t B p
  let A := (d.inverse s t B z I).padRows I.reserve
  let y := reserveChart z (d.extra s t B o z v I)
  let c := schedule s x t B p D r y
  let K := denominator s x t B
  let E := levelPower (fullCount s.leftModulus x)
  let T := fact o.far*E*fact c.horizon
  let V := scale o z K E c.mesh c.horizon
  let β := budget K T o.lifts o.rank (TerminalAmountReserve.level s x t B)
  let J := fact o.far*jets s x t B D c.mesh c.horizon
  let U := E*allUnits o (column c.mesh c.horizon) o.far (var 0)
  A.parts.tests V A.cost A.rows T o.placeCount o.lifts o.base o.far
    (auxiliaryRank x) β (quo o.rank two) J U v

def measurementsAt (a : Data 1) (G V : PTm 2) (P τ h q₁ q₂ : PTm 1) (I : ReservedParts) :=
  let x := cutoffCoordinate
  let o := data s x t B (level s x t D)
  let z := localChart o P τ h r a G V
  let K := denominator s x t B
  le d.F.count (pairs o.lifts (auxiliaryRank x)) ⋏
  le d.H.count (pairs o.lifts (auxiliaryRank x)) ⋏
  scalarFactors (family d.U.L.factor) I.cost o.lifts (pairT (z.extent o) d.U.u) K (var 0) ⋏
  regular d.U.L.factor o.lifts d.U.u ⋏
  d.comparisonsAt a P q₁ q₂ o.lifts (z.extent o) G V I.rows

theorem heights_at (a : Data 1) (G V : PTm 2) (P τ h q₁ q₂ : PTm 1) (I : ReservedParts)
    (A : Arch)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate))
    (hv : Γ ⊢[PRAAx] le one a.columnCount) (degree : Γ ⊢[PRAAx] le one a.degree)
    (power : Γ ⊢[PRAAx] le one P)
    (hq : Γ ⊢[PRAAx] le two q₁) (hp : Γ ⊢[PRAAx] le two q₂)
    (qwin : Γ ⊢[PRAAx] le q₁ (pw (cofinalBase s cutoffCoordinate t) (num 11)))
    (pwin : Γ ⊢[PRAAx] le q₂ (pw (cofinalBase s cutoffCoordinate t) (num 11)))
    (norm : Γ ⊢[PRAAx] zle A.volume (ZT.ofNat zero) ⋏ zle A.gamma (ZT.ofNat zero))
    (obs : Γ ⊢[PRAAx] d.measurementsAt s t B D r a G V P τ h q₁ q₂ I) :
    let x := cutoffCoordinate
    let o := data s x t B (level s x t D)
    let z := localChart o P τ h r a G V
    let y := reserveChart z (d.extra s t B o z a.columnCount I)
    (indexed Γ o.lifts ⊢[PRAAx] d.prices s t B D r z a.columnCount I) →
    (Γ ⊢[PRAAx] heights s t B D r a.columnCount y A) := by
  intro x o z y prices
  dsimp only [measurementsAt] at obs
  ipra_rcases obs as ⟨fsize,hsize,lift,live,tests⟩
  have high : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have hm : Γ ⊢[PRAAx] le two o.lifts := le_trans (by ipra_le!) (lifts_large s x t high)
  let R := d.inverse s t B z I
  have both := d.on_local_chart a P q₁ q₂ G V o τ h r I.reserve R degree hm hq hp tests
  exact joint_of_slots s x t B D r a.columnCount q₁ q₂ z d.F d.H I.parts I.cost
    (R.padRows I.reserve).rows A (d.U.forLevels d.X d.Y) left right sources.andE₁ sources.andE₂
    large div hB bounds hv degree power hq hp qwin pwin norm fsize hsize prices lift live
    both.andE₁ both.andE₂

def measurements (a : Data 1) (P τ h q₁ q₂ : PTm 1) (I : ReservedParts) (Z : PTm 2) (u w : ZB) :=
  let x := cutoffCoordinate
  let o := data s x t B (level s x t D)
  let G := Syn.shift (TerminalIndexNorm.auxiliaryNorm a)
  let V := Syn.shift (TerminalIndexNorm.volumeNorm a)
  let z := localChart o P τ h r a G V
  let K := denominator s x t B
  le d.F.count (pairs o.lifts (auxiliaryRank x)) ⋏
  le d.H.count (pairs o.lifts (auxiliaryRank x)) ⋏
  d.U.L.energies Z u w I.cost o.lifts d.U.u K (var 0) ⋏
  d.U.L.tailTests o.lifts d.U.u (z.extent o) ⋏
  d.comparisonsAt a P q₁ q₂ o.lifts (z.extent o) G V I.rows

theorem heights_of_models (a : Data 1) (P τ h q₁ q₂ : PTm 1) (I : ReservedParts)
    (Z : PTm 2) (u w : ZB) (A : Arch)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate))
    (hv : Γ ⊢[PRAAx] le one a.columnCount) (degree : Γ ⊢[PRAAx] le one a.degree)
    (power : Γ ⊢[PRAAx] le one P)
    (hq : Γ ⊢[PRAAx] le two q₁) (hp : Γ ⊢[PRAAx] le two q₂)
    (qwin : Γ ⊢[PRAAx] le q₁ (pw (cofinalBase s cutoffCoordinate t) (num 11)))
    (pwin : Γ ⊢[PRAAx] le q₂ (pw (cofinalBase s cutoffCoordinate t) (num 11)))
    (norm : Γ ⊢[PRAAx] zle A.volume (ZT.ofNat zero) ⋏ zle A.gamma (ZT.ofNat zero))
    (obs : Γ ⊢[PRAAx] d.measurements s t B D r a P τ h q₁ q₂ I Z u w) :
    let x := cutoffCoordinate
    let o := data s x t B (level s x t D)
    let z := normChart o P τ h r a
    let y := reserveChart z (d.extra s t B o z a.columnCount I)
    (indexed Γ o.lifts ⊢[PRAAx] d.prices s t B D r z a.columnCount I) →
    (Γ ⊢[PRAAx] heights s t B D r a.columnCount y A) := by
  have high : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have hd := (TerminalRateClearing.exact_scale s cutoffCoordinate t B
    sources.andE₁ sources.andE₂ high hB).andE₁
  intro x o z y prices
  dsimp only [measurements] at obs
  ipra_rcases obs as ⟨fsize,hsize,energy,tail,tests⟩
  have lift := Lift.scalarFactors_of_energy hd energy
  have cut := factors_of_integral lift (Lift.integralFactors_of_energy energy tail)
  exact d.heights_at s t B D r a (Syn.shift (TerminalIndexNorm.auxiliaryNorm a))
    (Syn.shift (TerminalIndexNorm.volumeNorm a)) P τ h q₁ q₂ I A left right sources large div
    hB bounds hv degree power hq hp qwin pwin norm
    (.andI fsize (.andI hsize (.andI cut (.andI (regular_of_scalarFactors lift) tests)))) prices

#print axioms heights_at
#print axioms heights_of_models

end NormModels
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
