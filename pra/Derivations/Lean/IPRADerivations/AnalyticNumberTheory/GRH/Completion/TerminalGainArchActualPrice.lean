import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchPriceJoin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchCofinalPeriod
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchLevelUpper

/-! The full arithmetic archimedean price on the actual cofinal diagram,
selected prime and stored right centre, at one shared harmonic mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchActualPrice

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelCofinalLog (cofinal_weight_guards)
open FinalLevelCofinalPower (integralNumerator integralDenominator piPrecision)
open FinalLevelPlaceCount (fullCount full_count_eq)
open FinalLevelTargetPower (levelPower scaledExponent)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (auxiliaryRank nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase cutoffWithPrincipal farCutoff windowWidth)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs originalSource harmonicHorizon)
open PrimeRemainderPlaceWeights (offWeight)
open PrincipalLevelComputedNorm (normData principalProduct)
open PrincipalLevelModulus (progressionModulus)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCenteredMesh (centreAt)
open TerminalGainArchBranchReserve (overhead)
open TerminalGainArchChain (lifts pack)
open TerminalGainArchCofinal (level levelAvailable chosen_window)
open TerminalGainArchDiagramPrograms (rows input)
open TerminalGainArchPeriod (period)
open TerminalGainArchScaledJet (jet)
open TerminalGainCofinalSource (data)
open private mesh_positive from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchCofinal

variable {Γ : List (Fm PTm 1)}

def meshFloor (s : Inputs) (x t : PTm 1) :=
  let b := cofinalBase s x t
  let m := nearRank x
  let f := fullCount s.leftModulus x
  let E := levelPower f
  x*b+(num 15*f+scaledExponent m f+E+two+num 23*E)

private def I (s : Inputs) (x t : PTm 1) :=
  principalProduct s.twist (progressionModulus s.leftModulus s.twist x) (cofinalBase s x t) (windowWidth s x t)

def levelDemand (s : Inputs) (x t D : PTm 1) :=
  let k := piPrecision s x
  let b := cofinalBase s x t
  let E := levelPower (fullCount s.leftModulus x)
  let T := FinalLevelPiBracket.denominator k
  let U := integralNumerator s x t D T
  let W := integralDenominator s x t (FinalLevelPiBracket.numerator k)
  fact (x*b)+I s x t*T+(U+W*pw (level s x t D) E)+pw b (num 22)+pw b E

def periodDemand (s : Inputs) (x t : PTm 1) :=
  let b := cofinalBase s x t
  let k := piPrecision s x
  let E := levelPower (fullCount s.leftModulus x)
  b+b*FinalLevelPiBracket.denominator k+pw b (num 20)+pw b (num 22)+pw b E

def rowDemand (b : PTm 1) := let H := pw b two; fact H*pw H H

def horizonDemand (s : Inputs) (x t D : PTm 1) :=
  let b := cofinalBase s x t
  levelDemand s x t D+periodDemand s x t+rowDemand b+pw b (num 25*nearRank x)+harmonicHorizon (atNear s x t)

/-- The original arithmetic prices, once the original prime-window test
returns a prime. All later mesh floors are explicit. -/
theorem cofinal (s : Inputs) (x t B D M L : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (hB : Γ ⊢[PRAAx] le one B)
    (Dlo : Γ ⊢[PRAAx] le one D)
    (Dhi : Γ ⊢[PRAAx] le D (pw (conductor s.leftModulus x*s.twist) (levelPower (fullCount s.leftModulus x))))
    (pair : Γ ⊢[PRAAx] normData s.twist (progressionModulus s.leftModulus s.twist x)
      (cofinalBase s x t) (windowWidth s x t))
    (supply : Γ ⊢[PRAAx] levelAvailable s x t D)
    (mesh : Γ ⊢[PRAAx] le (meshFloor s x t) M)
    (horizon : Γ ⊢[PRAAx] le (M*horizonDemand s x t D) L) :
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
    Γ ⊢[PRAAx] le (two*(F*F)*(f*R+f*E*O+E*m*c*a*W+f*E*m*c*a*cn))
      (two*(F*F)*(f*m*k*J+f*E*m*c*a*(Y+cp)+f*E*a*c*P)+two*(E*f)*(f*a*pw A (num 3))) := by
  intro p z f u c v rest b w a m k r E F A P Y W κ C G cfg src H cp cn V J y R O
  have place := le_trans (le_add_right _ _) large
  have guards := cofinal_weight_guards s x t B srcF srcG large orig
  have hf := guards.andE₂.andE₁
  have places := TerminalGainArchPlacePartition.cofinal s x t place srcF.andE₁ six
  have hc : Γ ⊢[PRAAx] le c f := le_trans (le_add_right _ _) places.andE₂
  have hM := mesh_positive a f (scaledExponent m f) E M hf mesh
  have leL (T : PTm 1) (hT : Γ ⊢[PRAAx] le T (horizonDemand s x t D)) : Γ ⊢[PRAAx] le (M*T) L :=
    le_trans (mul_le_mul_left M hT) horizon
  have hLevel := leL (levelDemand s x t D) (by ipra_le! using [horizonDemand])
  have hPeriod := leL (periodDemand s x t) (by ipra_le! using [horizonDemand])
  have hRow := leL (rowDemand (cofinalBase s x t)) (by ipra_le! using [horizonDemand])
  have hp := leL (pw (cofinalBase s x t) (num 25*nearRank x)) (by ipra_le! using [horizonDemand])
  have hH : Γ ⊢[PRAAx] le H L := le_trans
    (le_congr (one_mul H) (.eqRefl _) (mul_le_mul_right H hM)) (leL H (by ipra_le! using [H,cfg,horizonDemand]))
  have win := chosen_window s x t D srcF srcG large orig Dlo Dhi pair supply
  have bound := TerminalGainArchLevelUpper.cofinal s x t D p srcF srcG large orig Dlo Dhi pair win.andE₂.andE₂.andE₂
  have levelPay := TerminalGainArchCofinal.at_selected_level s x t B D M L srcF srcG large orig hB Dlo Dhi pair supply mesh hLevel
  have periodPay := TerminalGainArchCofinalPeriod.at_level s x t B D M L srcF srcG large orig hB hM Dhi pair hH hPeriod
  have rowPay := TerminalGainArchComputedChain.cofinal s x t B p M L E V srcF srcG six place hB hM hRow
    periodPay.andE₂.andE₂
  have branch := TerminalGainArchBranchReserve.cofinal s x t B p M L srcF srcG place hB hM bound hp
  have full : Γ ⊢[PRAAx] f ≐ z.placeCount := full_count_eq s.leftModulus x srcF.andE₁ six
  have vEq : Γ ⊢[PRAAx] monus z.placeCount u ≐ v := congrMonus full.eqSymm (.eqRefl _)
  have restEq : Γ ⊢[PRAAx] monus z.placeCount (c+u) ≐ rest := congrMonus full.eqSymm (.eqRefl _)
  have packEq : Γ ⊢[PRAAx] pack (monus z.placeCount (c+u)) k r M L E V y ≐ pack rest k r M L E V y :=
    Common.congrPairT (Common.congrPairT restEq (.eqRefl _)) (.eqRefl _)
  have rowsEq := congrAdd (.eqRefl (ap2 (sumF (lifts (rows true false))) m (pack c k r M L E V y)+
    ap2 (sumF (lifts (rows false true))) m (pack u k r M L E V y)))
    (congrAp2 (sumF (lifts (rows false false))) (.eqRefl m) packEq)
  have JetEq := congrAdd (.eqRefl (u*jet M L E V b)) (congrMul vEq (.eqRefl (jet M L E V w)))
  have MEq := congrMul (.eqRefl m) (congrAdd (.eqRefl (c*jet M L E V a)) (congrMul (.eqRefl k) JetEq))
  have reserve := congrMul (congrMul (congrMul (.eqRefl E) full.eqSymm) (.eqRefl a)) (.eqRefl (pw A (num 3)))
  have rowPay' : Γ ⊢[PRAAx] le (two*(F*F)*R)
      (two*(F*F)*(m*(c*(E*logNum M F (fact a)+a*V)+k*J))+E*f*a*pw A (num 3)) :=
    le_congr (congrMul (.eqRefl _) rowsEq) (congrAdd (congrMul (.eqRefl _) MEq) reserve) rowPay
  have OE := congrAdd (.eqRefl (F*overhead x m))
    (congrMul (congrMul (congrMul full.eqSymm (.eqRefl m)) (.eqRefl (pw r (num 8)))) (.eqRefl P))
  have errEq := congrMul (congrMul (congrMul (.eqRefl (num 32)) full.eqSymm) (.eqRefl a)) (.eqRefl A)
  have branch' : Γ ⊢[PRAAx] le (two*(F*F)*(O+num 32*f*a*A)) (f*a*pw A (num 3)) :=
    le_congr (congrMul (.eqRefl _) (congrAdd OE errEq))
      (congrMul (congrMul full.eqSymm (.eqRefl a)) (.eqRefl _)) branch
  exact TerminalGainArchPriceJoin.total f m c a k E F W (logNum M F (fact a)) Y A P cp cn C G V R J O hc
    periodPay.andE₁ levelPay rowPay' branch'

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchActualPrice
