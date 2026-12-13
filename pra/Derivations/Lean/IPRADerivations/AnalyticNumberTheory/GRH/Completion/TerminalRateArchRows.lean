import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateArchCredit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateLevel

/-! The actual archimedean row prices replace the explicit centre
correction on the selected prime and on the same harmonic mesh as
the signed gain. The centre enters the jets via the original period. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateArchRows

open_ipra
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' dvd_self')
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelCofinalLog (cofinal_weight_guards)
open FinalLevelCofinalPower (piPrecision)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs originalSource harmonicHorizon)
open PrimeRemainderPlaceWeights (offWeight)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCenteredMesh (centreAt)
open TerminalGainArchActualPrice (meshFloor horizonDemand)
open TerminalGainArchBranchReserve (overhead)
open TerminalGainArchChain (lifts pack)
open TerminalGainArchCofinal (level)
open TerminalGainArchDiagramPrograms (rows input)
open TerminalGainArchPeriod (period)
open TerminalGainArchScaledJet (jet)
open TerminalGainCofinalSource (data)
open TerminalGainScalarMeshBudget (rate)
open TerminalGainWeight (column)
open TerminalOriginalGainTranspose (allUnits)
open TerminalRateClearing (coefficient)
open TerminalRateLevel (normalize)
open private I from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchActualPrice

variable {Γ : List (Fm PTm 1)}

def diagram (s : Inputs) (x t B D M L : PTm 1) :=
  let p := level s x t D
  let z := data s x t B p
  let f := fullCount s.leftModulus x
  let u := length z.places
  let c := totalPlaceCount x
  let v := monus f u
  let rest := monus f (c+u)
  let b := z.base
  let w := offWeight x z.far b
  let a := x*b
  let m := z.lifts
  let k := z.rank
  let r := auxiliaryRank x
  let E := levelPower f
  let F := fact L
  let A := logNum M F b
  let P := logNum M F p
  let Y := logNum M F a
  let W := u*A+v*logNum M F w
  let κ := piPrecision s x
  let C := E*(logNum M F (I s x t)+logNum M F (FinalLevelPiBracket.denominator κ))+logNum M F D
  let G := E*logNum M F (FinalLevelPiBracket.numerator κ)
  let cfg := atNear s x t
  let src := originalSource cfg cfg.rightModulus
  let H := harmonicHorizon cfg
  let cp := centreAt H L (scalarAt src.centerPos (var 0))
  let cn := centreAt H L (scalarAt src.centerNeg (var 0))
  let V := period E F cp cn C G
  let J := u*jet M L E V b+v*jet M L E V w
  let y := input k r a b w
  let R := ap2 (sumF (lifts (rows true false))) m (pack c k r M L E V y)+
    ap2 (sumF (lifts (rows false true))) m (pack u k r M L E V y)+
    ap2 (sumF (lifts (rows false false))) m (pack rest k r M L E V y)
  let O := F*overhead x m+f*m*pw r (num 8)*P
  TerminalRateArchCredit.rows F f E m a k c A P Y W R J O

def width (s : Inputs) (x t L : PTm 1) :=
  let z := data s x t one zero
  let f := fullCount s.leftModulus x
  TerminalRateArchCredit.width (fact L) f (levelPower f) z.lifts (x*z.base)

def credit (s : Inputs) (x t B D M L : PTm 1) :=
  let z := data s x t B (level s x t D)
  let V := rate z.far
  let F := fact L
  let H := fact (harmonicHorizon (atNear s x t))
  let h := x*fact x*(z.far*fact z.far)
  let U := z.rank*allUnits z (column M L) z.far (var 0)
  TerminalRateArchCredit.credit z.base V H h (phi z.modulus) (length z.places) (totalPlaceCount x)
    (logNum M F x) (logNum M F z.far) (V*coefficient s x t) U (width s x t L) (diagram s x t B D M L)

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
    let w := width s x t L
    Γ ⊢[PRAAx] le one w ⋏ zle (credit s x t B D M L)
      (ZT.ofNat w*TerminalRateResidual.credit s x t B p M L) := by
  intro p w
  let z := data s x t B p
  let f := fullCount s.leftModulus x
  let cfg := atNear s x t
  let src := originalSource cfg cfg.rightModulus
  let H := harmonicHorizon cfg
  have principal : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x := le_trans (le_add_right _ _) large
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) principal
  have orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus := by
    rw [left]
    exact dvd_self' (Common.succ_pos (num 18479))
  have six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus := by
    rw [left]
    exact dvd_of_eq' (w := num 3080) (Common.succ_pos (num 5)) (by ipra_ring)
  have cert := TerminalRateSelected.selected s x t B D srcF srcG large orig div
    bounds.andE₁ bounds.andE₂
  have price := TerminalGainArchActualPrice.cofinal s x t B D M L srcF srcG principal orig six hB
    bounds.andE₁ bounds.andE₂ cert.andE₁ cert.andE₂.andE₁ mesh horizon
  refine .andI ?_ ?_
  · have guards := cofinal_weight_guards s x t B srcF srcG principal orig
    have hf : Γ ⊢[PRAAx] le one f := guards.andE₂.andE₁
    have hm : Γ ⊢[PRAAx] le one z.lifts := le_trans Common.one_le_two guards.andE₁
    have hb : Γ ⊢[PRAAx] le one z.base := le_trans guards.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
      guards.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
    have prior : Γ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) places
    have hx := le_trans (pw_one_le Common.one_le_two _) prior
    have hF := factorial_positive (Γ := Γ) L
    change Γ ⊢[PRAAx] le one (TerminalRateArchCredit.width (fact L) f (levelPower f) z.lifts (x*z.base))
    ipra_pos [hf,hm,hb,hx,hF] using [TerminalRateArchCredit.width,levelPower]
  · exact TerminalRateArchCredit.lower (fact L) f (levelPower f) z.lifts (x*z.base) z.rank
      (totalPlaceCount x) _ _ _ _ _ _ _ z.base (rate z.far) (fact H)
      (x*fact x*(z.far*fact z.far)) (phi z.modulus) (length z.places) (logNum M (fact L) x)
      (logNum M (fact L) z.far) (rate z.far*coefficient s x t)
      (z.rank*allUnits z (column M L) z.far (var 0))
      (centreAt H L (scalarAt src.centerPos (var 0))) (centreAt H L (scalarAt src.centerNeg (var 0))) price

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
    let w := width s x t L
    Γ ⊢[PRAAx] le one w ⋏ zle (credit s x t B D M L)
      (ZT.ofNat w*TerminalRateResidual.credit s x t B p M L) := by
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  exact at_discriminant s x t B (normalize s x seed) M L left srcF srcG large div hB
    (TerminalRateLevel.bounds s x t seed srcF srcG places) mesh horizon

#print axioms at_discriminant
#print axioms at_level

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateArchRows
