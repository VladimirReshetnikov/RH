import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalScalarReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RetainedMeshFloorGoal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerFinalSupply
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueSource

/-! Candidate regression probes. Copy to the Lake project root and run
`lake env lean ReviewProbes.lean` before and after edits. Not compiled here. -/
set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ReviewProbes
open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open PrimeRemainderHarmonicBound (remainderDen remainderNeg remainderPos)
open PrimeRemainderPairedNearBound (nearSource selectedCutoff)
open PrimeRemainderPairedSourceConfiguration (Inputs originalSource)
open PrimeRemainderWindowIntegerSmoothing (atCutoff)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalScalarReduction (leftAmount rightAmount)

/-- The left amount `T` of the terminal comparison: the positive near remainder and the negative far
remainders at the selected cutoff, cleared of all denominators and scaled by the rank denominator. -/
private def legacyLeftAmount (s : Inputs) (u c n m logDen : PTm 1) : PTm 1 :=
  let x : PTm 1 := var 0
  let N := selectedCutoff s u c
  let f := originalSource s s.leftModulus
  let g := originalSource s s.rightModulus
  let near := nearSource s n
  let cn := scalarAt f.centerNeg x
  let y := pairT N x
  let df := atCutoff f.arithmetic
  let dg := atCutoff g.arithmetic
  let F := remainderDen df y
  let G := remainderDen dg y
  let M := remainderNeg df y (scalarAt f.centerPos x)
  let R := remainderPos dg y (scalarAt g.centerNeg x)
  let D := remainderDen near x
  let J := u*(m*pw logDen (num 4))
  J*(u*F*G*remainderPos near x cn+D*(u*G*M+c*F*R))

/-- The right amount `W` of the terminal comparison: the same expression with all signs exchanged. -/
private def legacyRightAmount (s : Inputs) (u c n m logDen : PTm 1) : PTm 1 :=
  let x : PTm 1 := var 0
  let N := selectedCutoff s u c
  let f := originalSource s s.leftModulus
  let g := originalSource s s.rightModulus
  let near := nearSource s n
  let cp := scalarAt f.centerPos x
  let y := pairT N x
  let df := atCutoff f.arithmetic
  let dg := atCutoff g.arithmetic
  let F := remainderDen df y
  let G := remainderDen dg y
  let P := remainderPos df y (scalarAt f.centerNeg x)
  let S := remainderNeg dg y (scalarAt g.centerPos x)
  let D := remainderDen near x
  let J := u*(m*pw logDen (num 4))
  J*(u*F*G*remainderNeg near x cp+D*(u*G*P+c*F*S))

-- Definitional equality with the original object terms; no semantic shortcut.
example (s : Inputs) (u c n m logDen : PTm 1) :
    leftAmount s u c n m logDen = legacyLeftAmount s u c n m logDen := rfl
example (s : Inputs) (u c n m logDen : PTm 1) :
    rightAmount s u c n m logDen = legacyRightAmount s u c n m logDen := rfl

-- Preserve the original open premises. This is not a closed GRH proof.
open CompletionInput (divisor divisorContext)
open RetainedCharacterPerronGRHEndpoint (reportCutoff)
open PrincipalSourceFloor (SourceNodeFloor)
open RetainedMeshFloorGoal (RetainedMeshFloor)
example
    (floorN : SourceNodeFloor divisorContext reportCutoff reportCutoff divisor)
    (floor2N : SourceNodeFloor divisorContext reportCutoff (two*reportCutoff) divisor)
    (retainedN : RetainedMeshFloor divisorContext reportCutoff reportCutoff divisor)
    (retained2N : RetainedMeshFloor divisorContext reportCutoff (two*reportCutoff) divisor) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH :=
  RetainedMeshFloorGoal.grh_of_mesh_floors floorN floor2N retainedN retained2N

#print axioms RetainedMeshFloorGoal.grh_of_mesh_floors
#print axioms TerminalScalarReduction.near_bound_of_scalar
#print axioms PrimeWindowTowerFinalSupply.tower_supply
#print axioms SourceCoefficientReductionUniqueSource.source_search_result_closed
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ReviewProbes
