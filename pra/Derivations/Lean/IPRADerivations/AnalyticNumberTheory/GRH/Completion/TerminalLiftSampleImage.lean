import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianInitialTransport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftControlGain
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftEmbeddingImage

/-! # The sampled program preserves the decoded spaces

Read the two dimensions, the two projectors and the sampled action
at the same observation. The control program supplies all node data,
so the resulting identity holds for each path. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 44000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.PermutationBlocks (forward)
open LeanProofs.IPRA.PairedSum (sndB)
open GaussianFixedColumns (carries carries_congr)
open GaussianGridMatrix (cutWeights)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (data)
open TerminalLiftDiagramReader (projection controls)
open TerminalLiftKernel (Program)
open TerminalLiftPayload.Family (observationInput info)
open TerminalLiftTuple (edge)
open TerminalRateDiagramRows (rowProgram)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)}

theorem jet_carries (s : Inputs) (x t B D M L j T a J R l q h U w : PTm 1)
    (G σ choose : PTm 2) (e k v b extra p xπ z : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hj : Γ ⊢[PRAAx] lt j (data s x t one zero).lifts)
    (index : Γ ⊢[PRAAx] fstT e ≐ j) :
    let y := (adjusted s x t B D M L).y
    let o := observationInput T a x J R y l q h U w
    let P := projection rowProgram
    (Γ ⊢[PRAAx] inst2 choose e o ≐ controls k v b extra p xπ z) →
    (Γ ⊢[PRAAx] carries (inst2 (jetProgram G σ choose) e o) (inst2 P j o) (inst2 P (succ j) o)
      (inst2 widthProgram (succ j) o) (inst2 widthProgram j o)) := by
  intro y o P c
  have proj (i : PTm 1) := incoming_read s x t B D M L i T a J R l q h U w srcF six large
  have size (i : PTm 1) := width_read s x t B D M L i T a J R l q h U w srcF six large
  exact carries_congr (jet_read s x t B D M L j T a J R l q h U w G σ choose
    e k v b extra p xπ z srcF srcG six large hj index c) (proj j) (proj (succ j))
    (size (succ j)) (size j) (sampled_transition_carries s x t j srcF srcG six large hj
      k G σ v b extra p xπ z)

theorem Samples.program_carries (b : Samples) (s : Inputs) (x t D : PTm 1) (F : Program)
    (B M L j J R path t₀ a₀ i l h V : PTm 1) (d : Data 1) (A T : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hj : Γ ⊢[PRAAx] lt j (data s x t one zero).lifts) :
    let f := b.program s x t D F
    let y := (adjusted s x t B D M L).y
    let o := observationInput t₀ a₀ x J R y i l h V (info d A T (var 0))
    let P := projection rowProgram
    Γ ⊢[PRAAx] carries (f.matrix f.jet o path j) (inst2 P j o) (inst2 P (succ j) o)
      (f.width o (succ j)) (f.width o j) := by
  intro f y o P
  let e := edge F.radix o path j
  have read := control_read s x t D b.precision b.conjugate b.direction b.extra b.point b.piInput
    b.parameter d A T t₀ a₀ J R y i l h V e j (Γ := Γ) (fst_pair _ _)
  exact jet_carries s x t B D M L j t₀ a₀ J R i l h V (info d A T (var 0)) (cutWeights b.weights)
    (sndB forward) (b.controls s x t D) e _ _ _ _ _ _ _ srcF srcG six large hj (fst_pair _ _) read

#print axioms jet_carries
#print axioms Samples.program_carries

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
