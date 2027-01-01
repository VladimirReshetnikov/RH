import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftControlProgram
import IPRADerivations.Analysis.Integration.Gaussian.Bounds.GaussianGridWeightCut

/-! # A transition program with a uniform gain bound

Each program chooses a conjugate index, a direction and the grid
inputs. Reduction of the index and the norm test on the weights
make the bound independent of those choices. Identifying the
resulting matrix with a particular lift is a separate obligation. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 52000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.PermutationBlocks (forward)
open LeanProofs.IPRA.PairedSum (sndB)
open FinalLevelPlaceCount (fullCount cofinal_place_bounds)
open GaussianGridMatrix (cutWeights cut_weights)
open GaussianMatrixEnergy (squaredGain)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs harmonicHorizon)
open TerminalGainArchActualPrice (meshFloor)
open TerminalGainCofinalSource (data)
open TerminalGramProducer (ratio)
open TerminalLiftKernel (Program)
open TerminalLiftKernel.Program (quoteNum quoteDen)
open TerminalLiftPayload (packed rates)
open TerminalLiftPayload.Family (observationInput extraData info)
open TerminalLiftTuple (edge)
open TerminalRateJetPrice (diagramClocks)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)}

structure Samples where
  precision : PTm 1
  conjugate : PTm 2
  direction : PTm 2
  extra : PTm 2
  point : PTm 2
  piInput : PTm 2
  weights : PTm 2
  parameter : PTm 2

namespace Samples

variable (b : Samples) (s : Inputs) (x t D : PTm 1)

def controls := controlProgram s x t D b.precision b.conjugate b.direction b.extra b.point b.piInput b.parameter

def program (F : Program) : Program :=
  {F with dim := widthProgram, jet := jetProgram (cutWeights b.weights) (sndB forward) (b.controls s x t D)}

theorem gain (F : Program) (B M L j J path t₀ a₀ i l h V : PTm 1) (d : Data 1) (A T : PTm 1)
    (hJ : Γ ⊢[PRAAx] le one J)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B)
    (mesh : Γ ⊢[PRAAx] le (meshFloor s x t) M)
    (later : Γ ⊢[PRAAx] le (harmonicHorizon (atNear s x t)) L)
    (clocks : Γ ⊢[PRAAx] diagramClocks s x t D M L)
    (hj : Γ ⊢[PRAAx] lt j (data s x t one zero).lifts) :
    let P := b.program s x t D F
    let a := adjusted s x t B D M L
    let R := a.E*a.F
    let w := info d A T (var 0)
    let u := packed x J R a.y (extraData i l h V w)
    let o := observationInput t₀ a₀ x J R a.y i l h V w
    Γ ⊢[PRAAx] squaredGain (P.matrix P.jet o path j) (P.width o (succ j)) (P.width o j)
      (ratio (quoteNum rates j J u) (quoteDen rates j J u)) := by
  intro P a R w u o
  let e := edge F.radix o path j
  let run := fun g => inst2 g e o
  let f := fullCount s.leftModulus x
  have part := TerminalGainArchPlacePartition.cofinal s x t large srcF.andE₁ six
  have hf : Γ ⊢[PRAAx] le one f :=
    le_trans (cofinal_place_bounds s x t large).andE₁ (le_trans (le_add_left _ _) part.andE₂)
  have hr := (div_mod_at (x := run b.conjugate) (Common.pos_of_one_le hf)).andE₂
  have read := control_read s x t D b.precision b.conjugate b.direction b.extra b.point b.piInput
    b.parameter d A T t₀ a₀ J R a.y i l h V e j (Γ := Γ) (fst_pair _ _)
  exact sampled_program P s x t B D M L j J b.precision (rem (run b.conjugate) f) (run b.direction) x
    (cutWeights b.weights) (b.controls s x t D) (run b.extra) (run b.point) (run b.piInput)
    (pairT (weightLimit s x t j) (run b.parameter)) path t₀ a₀ i l h V w rfl rfl hJ srcF srcG six large
    hB mesh later clocks hj hr (le_refl _) (cut_weights _ _ _ _) read

#print axioms gain

end Samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
