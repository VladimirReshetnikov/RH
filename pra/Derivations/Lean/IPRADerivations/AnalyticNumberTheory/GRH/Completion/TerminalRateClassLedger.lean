import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateClassChange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDirection

/-! # The exact marked-place difference at the chosen prime

There are two nonnegative terms in addition to the signed remainder.
The error from the log mean adds to the available amount, while the
slack of the selected-level compensation subtracts from it. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateClassChange

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' dvd_self')
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelCofinalLog (cofinal_weight_guards)
open FinalLevelCofinalPower (piPrecision)
open FinalLevelLogTarget (meanNumerator)
open FinalLevelPlaceCount (fullCount full_count_eq)
open FinalLevelTargetPower (levelPower scaledExponent)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal cofinalBase)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs originalSource harmonicHorizon)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCenteredMesh (centreAt)
open TerminalGainArchActualPrice (meshFloor horizonDemand levelDemand periodDemand)
open TerminalGainArchCofinal (level)
open TerminalGainArchScaledJet (jet)
open TerminalGainCofinalSource (data cofinal_ready)
open TerminalGainScalarObservations (gainAmount)
open TerminalGainWeight (column)
open TerminalOriginalGainTranspose (classOne)
open TerminalRateDiagramMean (defect)
open TerminalRateDirection (periodAt)
open private mesh_positive from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchCofinal
open private I from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchActualPrice

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t B D M L : PTm 1)

private theorem discrepancy {a b c : PTm 1} (h : Γ ⊢[PRAAx] le a b ⋏ le b (a+c)) :
    Γ ⊢[PRAAx] le (monus b a) c := by
  ipra_le! with [eq_add_of_le h.andE₁,h.andE₂]

def levelSlack :=
  let p := level s x t D
  let z := data s x t B p
  let a := x*z.base
  let f := fullCount s.leftModulus x
  let E := levelPower f
  let F := fact L
  let W := meanNumerator (length z.places) f M F x z.far z.base
  let cfg := atNear s x t
  let g := originalSource cfg cfg.rightModulus
  let J := harmonicHorizon cfg
  let cp := centreAt J L (scalarAt g.centerPos (var 0))
  let cn := centreAt J L (scalarAt g.centerNeg (var 0))
  slack f z.lifts a E (logNum M F a) W cp cn (logNum M F z.base) (logNum M F p)
    (jet M L E (periodAt s x t D M L) a)

def meanError :=
  let z := data s x t B (level s x t D)
  let f := fullCount s.leftModulus x
  let u := length z.places
  let F := fact L
  let W := meanNumerator u f M F x z.far z.base
  defect f u W (logNum M F x) (logNum M F z.far) (logNum M F (x*z.base))

theorem at_discriminant
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s x))
    (mesh : Γ ⊢[PRAAx] le (meshFloor s x t) M)
    (horizon : Γ ⊢[PRAAx] le (M*horizonDemand s x t D) L) :
    let p := level s x t D
    let z := data s x t B p
    let b := z.base
    let a := x*b
    let m := z.lifts
    let f := fullCount s.leftModulus x
    let c := totalPlaceCount x
    let q := phi s.leftModulus
    let Z := z.far*fact x
    let S := fact z.far
    let E := levelPower f
    let F := fact L
    let P := logNum M F p
    let A := logNum M F b
    let H := jet M L E (periodAt s x t D M L) a
    let X := classOne z (column M L) z.far (var 0)
    let d := meanError s x t B D M L
    let R := levelSlack s x t B D M L
    let g (i : Bool) := gainAmount i (atNear s x t) (length z.places) c x M L
    Γ ⊢[PRAAx] le d (f*quo F M) ⋏
      (q*Z*(S*c*m*H)+S*Z*R+E*m*b*g true ≐
        q*Z*(S*c*E*a*P+E*m*X)+E*m*b*g false+E*S*a*Z*(m*d+num 32*f*A)) := by
  intro p z b a m f c q Z S E F P A H X d R g
  let u := length z.places
  let W := meanNumerator u f M F x z.far b
  let Y := logNum M F a
  let cfg := atNear s x t
  let J := harmonicHorizon cfg
  let src := originalSource cfg cfg.rightModulus
  let cp := centreAt J L (scalarAt src.centerPos (var 0))
  let cn := centreAt J L (scalarAt src.centerNeg (var 0))
  let k := piPrecision s x
  let C := E*(logNum M F (I s x t)+logNum M F (FinalLevelPiBracket.denominator k))+logNum M F D
  let G := E*logNum M F (FinalLevelPiBracket.numerator k)
  have principal : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x := le_trans (le_add_right _ _) large
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) principal
  have orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus := by
    rw [left]
    exact dvd_self' (Common.succ_pos (num 18479))
  have three : Γ ⊢[PRAAx] le (num 3) s.leftModulus := by rw [left]; ipra_le!
  have four : Γ ⊢[PRAAx] dvd (two*two) s.leftModulus := by
    rw [left]
    exact dvd_of_eq' (w := num 4620) (Common.pos_of_one_le (by ipra_pos)) (by ipra_ring)
  have six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus := by
    rw [left]
    exact dvd_of_eq' (w := num 3080) (Common.succ_pos (num 5)) (by ipra_ring)
  have cert := TerminalRateSelected.selected s x t B D sources.andE₁ sources.andE₂ large orig div
    bounds.andE₁ bounds.andE₂
  have guards := cofinal_weight_guards s x t B sources.andE₁ sources.andE₂ principal orig
  have ready := cofinal_ready s x t B p sources.andE₁ sources.andE₂ places hB three four six
  have hM := mesh_positive a f (scaledExponent (nearRank x) f) E M guards.andE₂.andE₁ mesh
  have leL (U : PTm 1) (h : Γ ⊢[PRAAx] le U (horizonDemand s x t D)) : Γ ⊢[PRAAx] le (M*U) L :=
    le_trans (mul_le_mul_left M h) horizon
  have hP := leL (periodDemand s x t) (by ipra_le! using [horizonDemand])
  have hD := leL (levelDemand s x t D) (by ipra_le! using [horizonDemand])
  have hJ : Γ ⊢[PRAAx] le J L := le_trans
    (le_congr (one_mul J) (.eqRefl _) (mul_le_mul_right J hM)) (leL J (by ipra_le! using [J,cfg,horizonDemand]))
  have hA : Γ ⊢[PRAAx] le (M*a) L := leL (x*cofinalBase s x t)
    (le_trans (LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus.le_fact _) (by
      ipra_le! using [horizonDemand,levelDemand]))
  have period := TerminalGainArchCofinalPeriod.at_level s x t B D M L sources.andE₁ sources.andE₂
    principal orig hB hM bounds.andE₂ cert.andE₁ hJ hP
  have price := TerminalGainArchCofinal.at_selected_level s x t B D M L sources.andE₁ sources.andE₂
    principal orig hB bounds.andE₁ bounds.andE₂ cert.andE₁ cert.andE₂.andE₁ mesh hD
  have row := marked f m a E Y W cp cn A P F (periodAt s x t D M L) C G (logNum M F (fact a))
    period.andE₁ price
  have bal := TerminalGainScalarCredit.class_balance s x t B p M L right ready
  have mean := TerminalGainArchMean.cofinal s x t B p M L sources.andE₁ six places ready hM hA
  have low := (eq_add_of_le mean.andE₁).eqSymm
  refine .andI ?_ (difference q c f x b z.far (fact x) S E m H P A u X Y W cp cn (logNum M F x)
    (logNum M F z.far) d R (g true) (g false) (full_count_eq _ _ sources.andE₁.andE₁ six) low row bal)
  exact discrepancy mean

#print axioms at_discriminant

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateClassChange
