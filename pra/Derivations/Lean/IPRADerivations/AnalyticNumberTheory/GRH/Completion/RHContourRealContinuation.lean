import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealPath
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideCapAssembly

/-! Transfer a real-axis continuation to the mass used by the
contour. The shifted start and the terminal exponent are exact on
the same mesh. The last stage needs no extra precision payment. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealContinuation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open ActualLaplacePole (base_of_disk)
open ActualScheduleFamily (at_stage stageGrid)
open WideCapAssembly (observedStageInputs observed_continuation_iteration)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open GaussianRationalMetric (bounded)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen weightBody argumentBody)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open RHContourMellinWindow (realSum)
open RHContourRealPath (start steps scale finish)
open SignedGammaWindowSelection.Grid (scalarAt)
open WindowBridgeSum (windowBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem mesh (g : Grid) (t x : PTm n) :
    Γ ⊢[PRAAx] nodeDen g x ≐ nodeDen (stageGrid g) (pairT t x) :=
  congrAp2 powF (at_stage g.gridClock t x).eqSymm (.eqRefl two)

/-- Each step may use its current coefficient estimate. Only the
backward schedule of the target precision is required. The signed Mellin polynomial may stop at any earlier node count M. -/
theorem bound (g : Grid) (Nw Dg G Bc : PTm 3) (demand : PR 3)
    (x M W C E D k A : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (hE : Γ ⊢[PRAAx] le one E)
    (hD : Γ ⊢[PRAAx] le one D) (hC : Γ ⊢[PRAAx] le C E)
    (hq : Γ ⊢[PRAAx] le one (scalarAt g.source.modulus x))
    (hj : Γ ⊢[PRAAx] scalarAt g.kernelNumerator x ≐ start W)
    (hw : Γ ⊢[PRAAx] scalarAt g.kernelDenominator x ≐ W)
    (hu : Γ ⊢[PRAAx] scalarAt g.shiftNumerator x ≐ one)
    (hv : Γ ⊢[PRAAx] scalarAt g.shiftDenominator x ≐ scale W E D) :
    let T := steps W C E D
    let h := stageGrid g
    let p := horizon demand T k zero x
    let Q := inst3 G T k x
    let d := inst3 Dg T k x
    (Γ ⊢[PRAAx] observedStageInputs h Nw Dg G Bc demand T k x) →
    (Γ ⊢[PRAAx] length (inst3 G zero p x) ≐ succ (inst3 Dg zero p x)) →
    (Γ ⊢[PRAAx] innerAgreement
      (buffer (weightBody h) (argumentBody h) (inst3 Dg zero p x) (inst3 Nw zero p x) (pairT zero x))
      (inst3 G zero p x) p) →
    (Γ ⊢[PRAAx] le M (inst3 Nw T k x)) →
    (Γ ⊢[PRAAx] length Q ≐ succ d) →
    (Γ ⊢[PRAAx] canonicalCoefficients Q d (succ d)) →
    (Γ ⊢[PRAAx] diskCap Q (num 4) one A one) →
    (Γ ⊢[PRAAx] bounded (realSum g (windowBody h) M x (scalarAt g.kernelClock x) C E (pairT T x))
      (one+A) one) := by
  intro T h p Q d inputs h₀ base hM hQ can cap
  have obs := observed_continuation_iteration h Nw Dg G Bc demand T k x inputs
    (base_of_disk h Nw Dg G p x h₀ base)
  have endpt := finish g x W C E D hW hE hD hC hj hw hu hv
  exact RHContourRealGrid.of_final g h M _ x (pairT T x) _ C E d Q k A
    (mesh g T x) (at_stage g.offset T x).eqSymm (at_stage g.kernelClock T x).eqSymm
    hE endpt.andE₁ endpt.andE₂ (le_congr (.eqRefl _) (at_stage g.source.modulus T x).eqSymm hq)
    hM hQ can cap obs

#print axioms bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealContinuation
