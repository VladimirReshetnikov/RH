import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateJetGap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateArchRows

/-! The direction amount at the exceptional prime, with the prescribed
period and a single pair of harmonic clocks for both columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDirection

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelCofinalLog (cofinal_weight_guards)
open FinalLevelCofinalPower (piPrecision)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower scaledExponent)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs originalSource harmonicHorizon)
open PrimeRemainderPlaceWeights (offWeight)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCenteredMesh (centreAt)
open TerminalGainArchActualPrice (meshFloor horizonDemand rowDemand periodDemand)
open TerminalGainArchCofinal (level)
open TerminalGainArchPeriod (period)
open TerminalGainArchScaledJet (jet)
open TerminalGainCofinalSource (data)
open TerminalGainWeight (column)
open TerminalOriginalGainTranspose (allUnits)
open TerminalRateLevel (normalize)
open private I from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchActualPrice

open private mesh_positive from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchCofinal

variable {Γ : List (Fm PTm 1)}


def periodAt (s : Inputs) (x t D M L : PTm 1) :=
  let E := levelPower (fullCount s.leftModulus x)
  let F := fact L
  let κ := piPrecision s x
  let C := E*(logNum M F (I s x t)+logNum M F (FinalLevelPiBracket.denominator κ))+logNum M F D
  let G := E*logNum M F (FinalLevelPiBracket.numerator κ)
  let cfg := atNear s x t
  let src := originalSource cfg cfg.rightModulus
  let H := harmonicHorizon cfg
  let cp := centreAt H L (scalarAt src.centerPos (var 0))
  let cn := centreAt H L (scalarAt src.centerNeg (var 0))
  period E F cp cn C G

def jets (s : Inputs) (x t B D M L : PTm 1) :=
  let z := data s x t B (level s x t D)
  let f := fullCount s.leftModulus x
  let u := length z.places
  let E := levelPower f
  let V := periodAt s x t D M L
  u*jet M L E V z.base+monus f u*jet M L E V (offWeight x z.far z.base)

def amount (s : Inputs) (x t B D M L : PTm 1) :=
  let z := data s x t B (level s x t D)
  let E := levelPower (fullCount s.leftModulus x)
  let U := allUnits z (column M L) z.far (var 0)
  TerminalRateJetGap.gap z.far (jets s x t B D M L) E U

def scale (s : Inputs) (x t B M L : PTm 1) :=
  let z := data s x t B zero
  let u := length z.places
  let f := fullCount s.leftModulus x
  let b := z.base
  let w := offWeight x z.far b
  fact z.far*levelPower f*(u*b+monus f u*w)*logNum M (fact L) b

theorem at_discriminant (s : Inputs) (x t B D M L : PTm 1)
    (left : s.leftModulus = num 18480)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s x))
    (mesh : Γ ⊢[PRAAx] le (meshFloor s x t) M)
    (horizon : Γ ⊢[PRAAx] le (M*horizonDemand s x t D) L) :
    let p := level s x t D
    let z := data s x t B p
    let E := levelPower (fullCount s.leftModulus x)
    let U := allUnits z (column M L) z.far (var 0)
    let Δ := amount s x t B D M L
    let Z := scale s x t B M L
    Γ ⊢[PRAAx] (E*U+Δ ≐ fact z.far*jets s x t B D M L) ⋏
      le (num 13*Z) Δ ⋏ le Δ (num 30*Z) := by
  intro p z E U Δ Z
  let H := harmonicHorizon (atNear s x t)
  have principal : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x := le_trans (le_add_right _ _) large
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) principal
  have orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus := by
    rw [left]
    exact dvd_self' (Common.succ_pos (num 18479))
  have cert := TerminalRateSelected.selected s x t B D srcF srcG large orig div
    bounds.andE₁ bounds.andE₂
  have guards := cofinal_weight_guards s x t B srcF srcG principal orig
  have hM := mesh_positive (x*z.base) (fullCount s.leftModulus x)
    (scaledExponent (nearRank x) (fullCount s.leftModulus x)) E M guards.andE₂.andE₁ mesh
  have leL (T : PTm 1) (hT : Γ ⊢[PRAAx] le T (horizonDemand s x t D)) : Γ ⊢[PRAAx] le (M*T) L :=
    le_trans (mul_le_mul_left M hT) horizon
  have hPeriod := leL (periodDemand s x t) (by ipra_le! using [horizonDemand])
  have hRow := leL (rowDemand (PrimeRemainderCofinalPrincipalLevel.cofinalBase s x t))
    (by ipra_le! using [horizonDemand])
  have hH : Γ ⊢[PRAAx] le H L := le_trans
    (le_congr (one_mul H) (.eqRefl _) (mul_le_mul_right H hM)) (leL H (by ipra_le! using [H,horizonDemand]))
  have price := TerminalGainArchCofinalPeriod.at_level s x t B D M L srcF srcG principal orig hB hM
    bounds.andE₂ cert.andE₁ hH hPeriod
  have unit := TerminalRateUnitBounds.cofinal s x t B p M L left srcF srcG places hB hM hRow
  have off := guards.andE₂.andE₂.andE₂.andE₂.andE₂
  exact TerminalRateJetGap.range M L E (periodAt s x t D M L) (length z.places)
    (monus (fullCount s.leftModulus x) (length z.places)) z.base (offWeight x z.far z.base)
    z.far U hM off.andE₁ off.andE₂ hRow price.andE₂ unit.andE₂

theorem at_level (s : Inputs) (x t B seed M L : PTm 1)
    (left : s.leftModulus = num 18480)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (mesh : Γ ⊢[PRAAx] le (meshFloor s x t) M)
    (horizon : Γ ⊢[PRAAx] le (M*horizonDemand s x t (normalize s x seed)) L) :
    let D := normalize s x seed
    let p := level s x t D
    let z := data s x t B p
    let E := levelPower (fullCount s.leftModulus x)
    let U := allUnits z (column M L) z.far (var 0)
    let Δ := amount s x t B D M L
    let Z := scale s x t B M L
    Γ ⊢[PRAAx] (E*U+Δ ≐ fact z.far*jets s x t B D M L) ⋏
      le (num 13*Z) Δ ⋏ le Δ (num 30*Z) := by
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  exact at_discriminant s x t B (normalize s x seed) M L left srcF srcG large div hB
    (TerminalRateLevel.bounds s x t seed srcF srcG places) mesh horizon

#print axioms at_discriminant
#print axioms at_level

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDirection
