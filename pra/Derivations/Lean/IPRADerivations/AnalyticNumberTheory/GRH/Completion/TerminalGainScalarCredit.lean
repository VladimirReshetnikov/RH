import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainScalarMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainCofinalCentered

/-! Express the lower gain available to the terminal comparison as
the original signed prime amount, its center correction and the
unchanged direction contribution. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainScalarCredit

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open PrimeRemainderHarmonicBound (SmoothingData logNum remainderPos remainderNeg)
open PrimeRemainderPairedSourceConfiguration (Inputs originalSource harmonicHorizon)
open PrimeRemainderPairedNearBound (nearSource)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalGainScalarAmounts (amount)
open TerminalGainScalarObservations (atInteger combined gainAmount)
open TerminalGainScalarMesh (errorBound)
open TerminalGainCofinalSource (data)
open TerminalCenteredMesh (centreAt)
open TerminalSmoothedMesh (withMesh)
open TerminalGainClassSmooth (smoothing)
open TerminalOriginalGainTranspose (classOne allUnits)
open TerminalGainWeight (column)

variable {Γ : List (Fm PTm 1)}

def correction (positive : Bool) (s : Inputs) (x t B P M L : PTm 1) :=
  let z := data s x t B P
  let config := atNear s x t
  let g := originalSource config config.rightModulus
  let H := x*fact x
  let K := z.far*fact z.far
  let q := phi z.modulus
  let c := totalPlaceCount x
  let u := length z.places
  let y : PTm 1 := var 0
  let gPos := centreAt (harmonicHorizon config) L (scalarAt g.centerPos y)
  let gNeg := centreAt (harmonicHorizon config) L (scalarAt g.centerNeg y)
  let xLog := logNum M (fact L) x
  let farLog := logNum M (fact L) z.far
  if positive then H*K*(u*xLog+c*q*(farLog+gPos))
  else H*K*(u*farLog+c*q*gNeg)

private theorem gain_amount_read (positive : Bool) (s : Inputs) (x t B P M L : PTm 1)
    (right : s.rightModulus = one) :
    let z := data s x t B P
    let config := atNear s x t
    let u := length z.places
    let c := totalPlaceCount x
    let f := originalSource config config.leftModulus
    let g := originalSource config config.rightModulus
    let H := harmonicHorizon config
    let y : PTm 1 := var 0
    gainAmount positive config u c x M L =
      combined positive (smoothing true true z M L) (smoothing true false z M L)
        (smoothing false false z M L) u c x z.far (phi z.modulus)
        (centreAt H L (scalarAt f.centerPos y)) (centreAt H L (scalarAt f.centerNeg y))
        (centreAt H L (scalarAt g.centerPos y)) (centreAt H L (scalarAt g.centerNeg y)) := by
  intro z config u c f g H y
  have full : withMesh (atInteger g.arithmetic z.far) M L = smoothing false false z M L := by
    change ({twist := s.twist, modulus := s.rightModulus, cutoff := z.far, mesh := M, horizon := L}
      : SmoothingData) = _
    rw [right]
    rfl
  unfold gainAmount
  change combined positive (smoothing true true z M L) (smoothing true false z M L)
    (withMesh (atInteger g.arithmetic z.far) M L) _ _ _ _ _ _ _ _ _ = _
  rw [full]
  rfl

/-- Exact class gain versus the three centered gain-grid observations.
The direction term is added to both sides before the mesh comparison. -/
theorem class_balance (s : Inputs) (x t B P M L : PTm 1)
    (right : s.rightModulus = one)
    (guards : Γ ⊢[PRAAx] TerminalGainCofinalSource.ready (data s x t B P) (totalPlaceCount x)) :
    let z := data s x t B P
    let config := atNear s x t
    let u := length z.places
    let c := totalPlaceCount x
    let q := phi z.modulus
    let y : PTm 1 := var 0
    let J := q*(z.far*fact x)
    let A := classOne z (column M L) z.far y
    Γ ⊢[PRAAx] J*A+z.base*(gainAmount false config u c x M L+correction false s x t B P M L) ≐
      z.base*(gainAmount true config u c x M L+correction true s x t B P M L) := by
  intro z config u c q y J A
  rw [gain_amount_read false s x t B P M L right,gain_amount_read true s x t B P M L right]
  let f := originalSource config config.leftModulus
  let g := originalSource config config.rightModulus
  let H := harmonicHorizon config
  exact TerminalGainCofinalCentered.balance s x t B P M L
    (centreAt H L (scalarAt f.centerPos y)) (centreAt H L (scalarAt f.centerNeg y))
    (centreAt H L (scalarAt g.centerPos y)) (centreAt H L (scalarAt g.centerNeg y)) guards

/-- Lower bound the full unrounded gain at the actual prime mesh from
the original scalar amounts. The term for the original direction
gain stays explicit and uses the identical logarithm column. -/
theorem credit (s : Inputs) (x t B P M L V : PTm 1)
    (right : s.rightModulus = one)
    (guards : Γ ⊢[PRAAx] TerminalGainCofinalSource.ready (data s x t B P) (totalPlaceCount x))
    (clocks : let z := data s x t B P
      Γ ⊢[PRAAx] TerminalGainScalarMesh.ready (atNear s x t) (length z.places) (totalPlaceCount x) M L V) :
    let z := data s x t B P
    let config := atNear s x t
    let u := length z.places
    let c := totalPlaceCount x
    let J := phi z.modulus*(z.far*fact x)
    let F := fact (harmonicHorizon config)
    let G := fact L
    let w := column M L
    let y : PTm 1 := var 0
    let A := classOne z w z.far y
    let D := z.rank*allUnits z w z.far y
    Γ ⊢[PRAAx] le (z.base*(V*G*amount true config u c x+V*F*correction true s x t B P M L)+
      V*F*J*D) (z.base*(V*G*amount false config u c x+V*F*correction false s x t B P M L+
      errorBound config u c x L)+V*F*J*(A+D)) := by
  intro z config u c J F G w y A D
  have hx := guards.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hN := guards.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have mesh := TerminalGainScalarMesh.compare config u c x M L V hx hN clocks
  have classAt := class_balance s x t B P M L right guards
  dsimp only at classAt mesh
  ipra_le! with [mul_le_mul_left z.base mesh,congrMul (.eqRefl (V*F)) classAt]
    using [z,config,u,c,J,F,G,w,y,A,D]

#print axioms class_balance
#print axioms credit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainScalarCredit
