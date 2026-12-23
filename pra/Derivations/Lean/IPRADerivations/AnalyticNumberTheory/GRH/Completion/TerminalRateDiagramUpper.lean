import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateProjectionAllowance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramLower

/-! Use the same count of all places as the main price and the
same exceptional-prime log in both halves of the diagram reserve. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 5100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramUpper

open_ipra
open TerminalRateProjectionAllowance (sourceAllowance)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelPlaceCount (fullCount full_count_eq)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open TerminalGainArchActualPrice (rowDemand)
open TerminalGainArchBranchReserve (overhead)
open TerminalGainArchChain (lifts pack)
open TerminalGainArchCofinal (level)
open TerminalGainArchDiagramPrograms (rows input)
open TerminalGainArchScaledJet (jet)
open TerminalGainCofinalSource (data)
open TerminalRateDiagramLower (main)
open TerminalRateDirection (periodAt)
open TerminalRateDirectionBalance (diagram branch)
open TerminalRateSchedule (window)

variable {Γ : List (Fm PTm 1)}

/-- The class count and projector cost x^99 per column. Keep two units for rounding. -/
theorem projected_with_rounding (s : Inputs) (x t B D M L : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B) (hM : Γ ⊢[PRAAx] le one M)
    (win : Γ ⊢[PRAAx] window (data s x t B (level s x t D)))
    (paid : Γ ⊢[PRAAx] le (M*rowDemand (data s x t B (level s x t D)).base) L)
    (levelPaid : let z := data s x t B (level s x t D)
      Γ ⊢[PRAAx] le (M*pw z.base (num 25*z.lifts)) L)
    (period : let F := fact L
      let E := levelPower (fullCount s.leftModulus x)
      let A := logNum M F (data s x t B (level s x t D)).base
      Γ ⊢[PRAAx] le (two*E*A+periodAt s x t D M L+num 4*E*quo F M) (num 30*E*A)) :
    let p := level s x t D
    let z := data s x t B p
    let f := fullCount s.leftModulus x
    let E := levelPower f
    let F := fact L
    let A := logNum M F z.base
    let O := branch x z.lifts f F (logNum M F p)
    Γ ⊢[PRAAx] le (F*F*(diagram s x t B D M L+E*(O+sourceAllowance f (x*z.base) A+F*(pw x (num 99)+two))))
      (F*F*main s x t B D M L+E*f*(x*z.base)*pw A (num 3)) := by
  intro p z f E F A O
  let b := z.base
  let a := x*b
  let m := z.lifts
  let k := z.rank
  let r := auxiliaryRank x
  let c := totalPlaceCount x
  let u := length z.places
  let w := offWeight x z.far b
  let V := periodAt s x t D M L
  let y := input k r a b w
  let P := logNum M F p
  have rowPay := TerminalGainArchComputedChain.cofinal s x t B p M L E V srcF srcG six large hB hM paid period
  have reservePay := TerminalGainArchBranchReserve.cofinal s x t B p M L srcF srcG large hB hM win.andE₂ levelPaid
  have full : Γ ⊢[PRAAx] f ≐ z.placeCount := full_count_eq s.leftModulus x srcF.andE₁ six
  have vEq := congrMonus full.eqSymm (Prf.eqRefl u)
  have restEq := congrMonus full.eqSymm (Prf.eqRefl (c+u))
  have packEq : Γ ⊢[PRAAx] pack (monus z.placeCount (c+u)) k r M L E V y ≐
      pack (monus f (c+u)) k r M L E V y :=
    Common.congrPairT (Common.congrPairT restEq (.eqRefl _)) (.eqRefl _)
  have rowsEq := congrAdd (.eqRefl (ap2 (sumF (lifts (rows true false))) m (pack c k r M L E V y)+
    ap2 (sumF (lifts (rows false true))) m (pack u k r M L E V y)))
    (congrAp2 (sumF (lifts (rows false false))) (.eqRefl m) packEq)
  have JetEq := congrAdd (.eqRefl (u*jet M L E V b)) (congrMul vEq (.eqRefl (jet M L E V w)))
  have MEq := congrMul (.eqRefl m) (congrAdd (.eqRefl (c*jet M L E V a)) (congrMul (.eqRefl k) JetEq))
  have reserve := congrMul (congrMul (congrMul (.eqRefl E) full.eqSymm) (.eqRefl a)) (.eqRefl (pw A (num 3)))
  have top : Γ ⊢[PRAAx] le (two*(F*F)*diagram s x t B D M L)
      (two*(F*F)*main s x t B D M L+E*f*a*pw A (num 3)) :=
    le_congr (congrMul (.eqRefl _) rowsEq) (congrAdd (congrMul (.eqRefl _) MEq) reserve) rowPay
  have OE := congrAdd (.eqRefl (F*overhead x m))
    (congrMul (congrMul (congrMul full.eqSymm (.eqRefl m)) (.eqRefl (pw r (num 8)))) (.eqRefl P))
  have errEq := congrMul (congrMul (congrMul (.eqRefl (num 32)) full.eqSymm) (.eqRefl a)) (.eqRefl A)
  have low : Γ ⊢[PRAAx] le (two*(F*F)*(O+num 32*f*a*A)) (f*a*pw A (num 3)) :=
    le_congr (congrMul (.eqRefl _) (congrAdd OE errEq))
      (congrMul (congrMul full.eqSymm (.eqRefl a)) (.eqRefl _)) reservePay
  have projection := TerminalRateProjectionAllowance.with_rounding s x t B p M L srcF srcG six large hB hM levelPaid
  have charged := le_trans (mul_le_mul_left (two*(F*F)) (add_le_add_left O projection)) low
  apply Common.mul_cancel_le (Common.one_le_two (Γ := Γ))
  ipra_le! with [top,mul_le_mul_left E charged] using [a,b]

theorem projected (s : Inputs) (x t B D M L : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B) (hM : Γ ⊢[PRAAx] le one M)
    (win : Γ ⊢[PRAAx] window (data s x t B (level s x t D)))
    (paid : Γ ⊢[PRAAx] le (M*rowDemand (data s x t B (level s x t D)).base) L)
    (levelPaid : let z := data s x t B (level s x t D)
      Γ ⊢[PRAAx] le (M*pw z.base (num 25*z.lifts)) L)
    (period : let F := fact L
      let E := levelPower (fullCount s.leftModulus x)
      let A := logNum M F (data s x t B (level s x t D)).base
      Γ ⊢[PRAAx] le (two*E*A+periodAt s x t D M L+num 4*E*quo F M) (num 30*E*A)) :
    let p := level s x t D
    let z := data s x t B p
    let f := fullCount s.leftModulus x
    let E := levelPower f
    let F := fact L
    let A := logNum M F z.base
    let O := branch x z.lifts f F (logNum M F p)
    Γ ⊢[PRAAx] le (F*F*(diagram s x t B D M L+E*(O+F*pw x (num 99))))
      (F*F*main s x t B D M L+E*f*(x*z.base)*pw A (num 3)) := by
  intro p z f E F A O
  have h := projected_with_rounding s x t B D M L srcF srcG six large hB hM win paid levelPaid period
  ipra_le sl h + 𝔞 (F*F*E*(sourceAllowance f (x*z.base) A+F*two))

theorem cofinal (s : Inputs) (x t B D M L : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B) (hM : Γ ⊢[PRAAx] le one M)
    (win : Γ ⊢[PRAAx] window (data s x t B (level s x t D)))
    (paid : Γ ⊢[PRAAx] le (M*rowDemand (data s x t B (level s x t D)).base) L)
    (levelPaid : let z := data s x t B (level s x t D)
      Γ ⊢[PRAAx] le (M*pw z.base (num 25*z.lifts)) L)
    (period : let F := fact L
      let E := levelPower (fullCount s.leftModulus x)
      let A := logNum M F (data s x t B (level s x t D)).base
      Γ ⊢[PRAAx] le (two*E*A+periodAt s x t D M L+num 4*E*quo F M) (num 30*E*A)) :
    let p := level s x t D
    let z := data s x t B p
    let f := fullCount s.leftModulus x
    let E := levelPower f
    let F := fact L
    let A := logNum M F z.base
    let O := branch x z.lifts f F (logNum M F p)
    Γ ⊢[PRAAx] le (F*F*(diagram s x t B D M L+E*O))
      (F*F*main s x t B D M L+E*f*(x*z.base)*pw A (num 3)) := by
  intro p z f E F A O
  have h := projected s x t B D M L srcF srcG six large hB hM win paid levelPaid period
  exact le_trans (mul_le_mul_left (F*F) (add_le_add_left _ (mul_le_mul_left E (le_add_right _ _)))) h

#print axioms projected_with_rounding
#print axioms projected

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramUpper
