import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftSeedGain

/-! # The square sample underlying a rectangular edge

Read the conjugation, direction, grid and weights from the same
control program as the lift. Only the diagram inclusion and the
initial seed remain to be applied on the right. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 84000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit.Samples

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.PermutationBlocks (forward)
open LeanProofs.IPRA.PairedSum (sndB)
open FinalLevelPlaceCount (fullCount)
open GaussianCoefficientNameBounds (unit)
open GaussianGridMatrix (cutWeights)
open GaussianMatrixEnergy (firstStep initial_step_at subst_firstStep)
open GaussianRationalPolarSample (numerator denominator)
open GaussianRationalRightMapRank (rightMap)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (data)
open TerminalLiftKernel (Program)
open TerminalLiftPayload.Family (info observationInput)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)} (b : Samples) (s : Inputs) (x t D : PTm 1)

def square (j e o : PTm 1) :=
  let run := fun f => inst2 f e o
  let k := b.precision
  let a := liftRadius s x t D k
  let r := rem (run b.conjugate) (fullCount s.leftModulus x)
  let v := conjugateData s x t j r (numerator a.1 (run b.direction) (unit k))
  let d := denominator a.2 (run b.direction) (unit k)
  edgeMatrix s x t j k (cutWeights b.weights) (sndB forward) v d
    (run b.extra) (run b.point) (run b.piInput) (pairT (weightLimit s x t j) (run b.parameter))

variable (F : Program) (B K L j e τ a J R i l h U : PTm 1) (d : Data 1) (A T : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hj : Γ ⊢[PRAAx] lt j (data s x t one zero).lifts)
    (index : Γ ⊢[PRAAx] fstT e ≐ j)

include srcF srcG six large hj index


theorem square_read :
    let y := (adjusted s x t B D K L).y
    let o := observationInput τ a x J R y i l h U (info d A T (var 0))
    let r := edgeWidth s x t j
    Γ ⊢[PRAAx] inst2 (b.program s x t D F).jet e o ≐
      rightMap (b.square s x t D j e o) (edgeEmbedding s x t j) r r (levelWidth s x t j) := by
  intro y o r
  let run := fun f => inst2 f e o
  let k := b.precision
  let c := liftRadius s x t D k
  let u := rem (run b.conjugate) (fullCount s.leftModulus x)
  let v := conjugateData s x t j u (numerator c.1 (run b.direction) (unit k))
  have read := control_read s x t D k b.conjugate b.direction b.extra b.point b.piInput b.parameter
    d A T τ a J R y i l h U e j index
  exact jet_read s x t B D K L j τ a J R i l h U (info d A T (var 0))
    (cutWeights b.weights) (sndB forward) (b.controls s x t D) e k v
    (denominator c.2 (run b.direction) (unit k)) (run b.extra) (run b.point) (run b.piInput)
    (pairT (weightLimit s x t j) (run b.parameter)) srcF srcG six large hj index read

theorem startJet_read (W : PTm 1) (hw : Γ ⊢[PRAAx] W ≐ one) :
    let y := (adjusted s x t B D K L).y
    let o := observationInput τ a x J R y i l h U (info d A T (var 0))
    let r := edgeWidth s x t j
    let k := levelWidth s x t j
    Γ ⊢[PRAAx] inst2 (b.startJet s x t D W F) e o ≐ firstStep j
      (rightMap (b.square s x t D j e o) (edgeEmbedding s x t j) r r k)
      (seedColumn s x t) r k one := by
  intro y o r k
  refine (initial_step_at widthProgram (queryReader W) (b.program s x t D F).jet
    (queryReader (seedColumn s x t)) o index).eqTrans ?_
  have act := b.square_read s x t D F B K L j e τ a J R i l h U d A T srcF srcG six large hj index
  have size (n : PTm 1) := width_read s x t B D K L n τ a J R i l h U (info d A T (var 0)) srcF six large
  ipra_rw [act,query_read d A T τ a x J R y i l h U e (seedColumn s x t),
    (size (succ j)).eqTrans (levelWidth_succ s x t j),size j,(query_read d A T τ a x J R y i l h U j W).eqTrans hw]
    using [subst_firstStep]

#print axioms square_read
#print axioms startJet_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit.Samples
