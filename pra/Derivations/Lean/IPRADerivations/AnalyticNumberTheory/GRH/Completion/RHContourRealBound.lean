import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealClocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealObservedCentre

/-! Bound the real majorant by the cap at the last germ plus one.
The cap does not depend on the length of the prefix being tested. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ActualScheduleAssembly (onSchedule initialDemand)
open ActualScheduleClock (degreeProgram)
open ActualScheduleFamily (stageGrid)
open ActualScheduleWindow (windowProgram)
open BlockCoverFloor (final_window_le)
open ChartRecentringGuard (constantCap)
open FinitePolePilotChain (diskCap disk_cap_at)
open FinitePolePilotDisk (innerAgreement)
open FinitePolePilotIteration (stageObservation)
open FinitePolePilotTail (positive_terms_mono)
open FinitePolePilotTransfer (coefficients_of_disk)
open GaussianPositiveRealArithmetic (positiveTerms)
open GaussianCoefficientNameBounds (unit_positive)
open GaussianRationalDistanceOrder (distance_radius_mono_den norm_from_distance_same)
open GaussianRationalHorner (evaluate qzero)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open MomentCapsSchedule (capLength)
open OneBlockNodesStage (stageDemand stageK)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open RHContourMellinWindow (realSum)
open RHContourRealClocks (clocks largest extra schedule)
open RHContourRealMass (prefix_of_total)
open RHContourRealObservedCentre (distance_at_zero)
open RHContourRealPath (steps start scale room finish)
open RHContourRealWeights (body positive_rows terminal)
open SignedGammaWindowSelection.Grid (scalarAt)
open SlackScheduleStage (kernelRoom)
open WideCapAssembly (wideGermInputs)

variable {n : ℕ} {Γ : List (Fm PTm n)} (g : Grid)

def path (x W C E D : PTm n) : Fm PTm n :=
  le one W ⋏ le one E ⋏ le one D ⋏ le C E ⋏
  (scalarAt g.kernelNumerator x ≐ start W) ⋏ (scalarAt g.kernelDenominator x ≐ W) ⋏
  (scalarAt g.shiftNumerator x ≐ one) ⋏ (scalarAt g.shiftDenominator x ≐ scale W E D)

theorem unsaturated (x W C E D : PTm n) (h : Γ ⊢[PRAAx] path g x W C E D) :
    Γ ⊢[PRAAx] kernelRoom g (steps W C E D) x := by
  unfold path at h
  ipra_rcases h as ⟨_,hE,_,hC,hj,hw,hu,hv⟩
  unfold kernelRoom
  ipra_rw [hj,hw,hu,hv]
  exact room _ _ _ _ _ hE hC (le_refl _)

variable (μ : PTm 2) (c : PTm 1) (G : PTm 3)

abbrev windows := windowProgram (stageGrid g) (constantCap c)

/-- The initial disk compares the actual sum with the chosen germ.
The final disk needs only a size bound. -/
def disks (T P x A : PTm n) : Fm PTm n :=
  let p := initialDemand (constantCap c) (extra g c) T P x
  let d₀ := inst3 degreeProgram zero p x
  let Q₀ := inst3 G zero p x
  let Q := inst3 G T P x
  let d := inst3 degreeProgram T P x
  (length Q₀ ≐ succ d₀) ⋏
  innerAgreement (buffer (body g μ) (argumentBody (stageGrid g)) d₀
    (inst3 (windows g c) zero p x) (pairT zero x)) Q₀ p ⋏
  onSchedule T (wideGermInputs G (constantCap c) (stageDemand g c)
    (var 0) (stageK g c (Syn.shift T) (Syn.shift P) (var 0) (Syn.shift x)) (Syn.shift x)) ⋏
  (length Q ≐ succ d) ⋏ canonicalCoefficients Q d (succ d) ⋏ diskCap Q (num 4) one A one

/-- Read the final positive mass from the terminal observation, which
can also be produced together with determinant margins. -/
theorem mass_of_centre (M x W C E D P A : PTm n) (route : Γ ⊢[PRAAx] path g x W C E D) :
    let T := steps W C E D
    let Q := inst3 G T P x
    let d := inst3 degreeProgram T P x
    (Γ ⊢[PRAAx] positiveTerms μ (largest g c T P x) x) →
    (Γ ⊢[PRAAx] length Q ≐ succ d) →
    (Γ ⊢[PRAAx] canonicalCoefficients Q d (succ d)) →
    (Γ ⊢[PRAAx] bounded (evaluate Q qzero) A one) →
    (Γ ⊢[PRAAx] le M (inst3 (windows g c) T P x)) →
    (Γ ⊢[PRAAx] stageObservation (body g μ) (argumentBody (stageGrid g)) (windows g c)
      degreeProgram G T P x) →
    (Γ ⊢[PRAAx] bounded (realSum g μ M x (scalarAt g.kernelClock x) C E x) (one+A) one) := by
  intro T Q d pos len can cap hM obs
  unfold path at route
  ipra_rcases route as ⟨hW,hE,hD,hC,hj,hw,hu,hv⟩
  have last := finish g x W C E D hW hE hD hC hj hw hu hv
  have signs := positive_terms_mono _ _ _ _ (final_window_le g (constantCap c) (extra g c) T P x) pos
  have close := distance_at_zero _ _ _ _ _ _ _ len can obs
  have full := norm_from_distance_same (le_refl _)
    (distance_radius_mono_den (le_refl _) (unit_positive P) close) cap
  have part := prefix_of_total _ _ _ _ _ hM (positive_rows g μ _ T x signs) full
  exact bound_congr (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _
    (terminal g μ M T x C E hE last.andE₁ last.andE₂)).eqSymm (.eqRefl _) (.eqRefl _) part

theorem mass_of_observation (M x W C E D P A : PTm n) (route : Γ ⊢[PRAAx] path g x W C E D) :
    let T := steps W C E D
    let Q := inst3 G T P x
    let d := inst3 degreeProgram T P x
    (Γ ⊢[PRAAx] positiveTerms μ (largest g c T P x) x) →
    (Γ ⊢[PRAAx] length Q ≐ succ d) →
    (Γ ⊢[PRAAx] canonicalCoefficients Q d (succ d)) →
    (Γ ⊢[PRAAx] diskCap Q (num 4) one A one) →
    (Γ ⊢[PRAAx] le M (inst3 (windows g c) T P x)) →
    (Γ ⊢[PRAAx] stageObservation (body g μ) (argumentBody (stageGrid g)) (windows g c)
      degreeProgram G T P x) →
    (Γ ⊢[PRAAx] bounded (realSum g μ M x (scalarAt g.kernelClock x) C E x) (one+A) one) := by
  intro T Q d pos len can cap
  exact mass_of_centre g μ c G M x W C E D P A route pos len can
    (disk_cap_at _ _ _ _ _ qzero cap (by ipra_bound_arith))

theorem mass (M x W C E D P A : PTm n) (route : Γ ⊢[PRAAx] path g x W C E D) :
    let T := steps W C E D
    (Γ ⊢[PRAAx] clocks g c T P x) →
    (Γ ⊢[PRAAx] positiveTerms μ (largest g c T P x) x) →
    (Γ ⊢[PRAAx] disks g μ c G T P x A) →
    (Γ ⊢[PRAAx] le M (inst3 (windows g c) T P x)) →
    (Γ ⊢[PRAAx] bounded (realSum g μ M x (scalarAt g.kernelClock x) C E x) (one+A) one) := by
  intro T budget pos hd hM
  have data := unsaturated g x W C E D route
  unfold disks at hd
  ipra_rcases hd as ⟨len₀,base,germs,len,can,cap⟩
  have inputs := schedule g c μ G T P x budget data pos germs
  have obs := RHContourRealStep.iterate g μ (constantCap c) (capLength c) G T P x inputs
    (coefficients_of_disk _ _ _ _ _ _ _ len₀ base)
  exact mass_of_observation g μ c G M x W C E D P A route pos len can cap hM obs

#print axioms mass_of_centre
#print axioms mass_of_observation
#print axioms mass

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealBound
