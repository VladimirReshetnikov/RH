import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourCorrectionCentre
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealJointStep
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealModelCentre
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealWeightedBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealWeightedSlope

/-! The actual corrected Mellin observation supplies the weighted
determinant slope on the real unit interval. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealCorrectedSlope

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ActualScheduleClock (degreeProgram)
open BlockCoverFloor (stage_window_le)
open ChartRecentringGuard (constantCap)
open FinitePolePilotIteration (stageObservation)
open FinitePolePilotTail (positive_terms_mono)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianPositiveRealArithmetic (positive positiveTerms)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (canonical evaluate qmul qzero)
open GaussianRationalLowerBounds (lower reciprocal_identity_of_lower)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalReciprocal (reciprocal qone)
open GaussianRationalRootLogDerivative (rootSum)
open OneBlockNodesStage (stageDemand stageK)
open PoleSumChart (polarApart)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open RationalValueBounds (upper)
open RHContourCorrectionPath (guards program)
open RHContourRealClocks (extra largest)
open RHContourRealJointStep (argument windows)
open WeightedContourTables (chartOne)
open TubeMarksNodes (factorsApart)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem at_unit_with_radius (K rb f r R S μ Q d : PTm 1) (ctr : PTm 2)
    (g : Grid) (c : PTm 1) (amplitude : PTm 2) (T P x A B F M V A0 AR t a D Nf Jβ Mt h U E M₀ : PTm n) :
    let p := ap3 (stageDemand g c) t (stageK g c T P t x) x
    let z := inst2 ctr t x
    let r₀ := inst1 r x
    let f₀ := inst1 f x
    let Ru := inst1 R x
    let Rt := inst1 S x
    let b₀ := inst1 rb x
    let K₀ := inst1 K x
    (Γ ⊢[PRAAx] guards K f r R S μ Q d g c T P x A B F M V A0 AR) →
    (Γ ⊢[PRAAx] lt t T) →
    (Γ ⊢[PRAAx] stageObservation (RHContourRealJointStep.weight g amplitude) (argument g) (windows g c)
      degreeProgram (program K rb f r R S μ Q d ctr) t p x) →
    (Γ ⊢[PRAAx] positiveTerms amplitude (largest g c T P x) x) →
    (Γ ⊢[PRAAx] canonical z) →
    (Γ ⊢[PRAAx] polarApart b₀ r₀ Ru Rt z one F) →
    (Γ ⊢[PRAAx] factorsApart Ru (chartOne r₀) one F) →
    (Γ ⊢[PRAAx] factorsApart Rt (chartOne r₀) one F) →
    (Γ ⊢[PRAAx] le one D) →
    (Γ ⊢[PRAAx] le a D) →
    (Γ ⊢[PRAAx] qsub z r₀ ≐ radiusPoint a D) →
    (Γ ⊢[PRAAx] le one Jβ) →
    (Γ ⊢[PRAAx] lower (qsub z b₀) one Jβ) →
    (Γ ⊢[PRAAx] bounded K₀ M₀ one) →
    (Γ ⊢[PRAAx] bounded (RHContourRealModelReference.anchor f₀ r₀ Ru Rt) M₀ one) →
    (Γ ⊢[PRAAx] positive f₀) →
    (Γ ⊢[PRAAx] bounded f₀ Nf one) →
    (Γ ⊢[PRAAx] qmul f₀ (reciprocal f₀) ≐ qone) →
    (Γ ⊢[PRAAx] bounded (rootSum Rt (length Rt) z) Mt one) →
    (Γ ⊢[PRAAx] positive h) →
    (Γ ⊢[PRAAx] bounded h U E) →
    (Γ ⊢[PRAAx] le one E) →
    (Γ ⊢[PRAAx] upper (fstT (qmul h (rootSum Ru (length Ru) z))) (fstT (qzero : PTm n))
      ((Nf*(one+(A+A*two)+one)+(Nf*(M₀*Jβ)+(one+Nf*M₀))+Mt)*U) E) := by
  intro p z r₀ f₀ Ru Rt b₀ K₀ fixed ht seen nonneg center far farU farT
    hD ha axis hJβ barrier hK hκ hf hNf fInv twist hsign hstep hE
  have correction := RHContourCorrectionCentre.read K rb f r R S μ Q d ctr g c T P x
    A B F M V A0 AR t fixed ht
  have modelGuards := fixed.andE₁
  unfold RHContourCorrectionModel.guards at modelGuards
  ipra_rcases modelGuards as ⟨hF,_,_,bounds,_,_,_,_,_,_⟩
  have coord := RHContourRealWeightedBudget.unit_signs r₀ z a D hD ha axis
  have estimate := RHContourRealWeightedBudget.bounds K₀ b₀ f₀ r₀ Ru Rt z Nf M₀ Jβ
    hJβ hf hNf coord.andE₁ coord.andE₂ hK hκ barrier
  have approx := RHContourRealModelCentre.approximate K rb f r R S μ ctr t p x F M zero hF center far bounds
  have near := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (pw_zero two) approx
  have sInv := reciprocal_identity_of_lower (qsub z r₀) one F (le_refl _) hF far.andE₂.andE₂.andE₂
  have model := RHContourRealWeightedModel.scaled K₀ b₀ f₀ r₀ Ru Rt z one F (le_refl _) hF fInv sInv
    far.andE₂.andE₁ far.andE₁ farU farT
  let N := inst3 (windows g c) t p x
  have short : Γ ⊢[PRAAx] le N (largest g c T P x) :=
    stage_window_le g (constantCap c) (extra g c) T P t x ht
  have signs := RHContourRealWeights.positive_rows g amplitude N t x (positive_terms_mono _ _ _ _ short nonneg)
  exact RHContourRealWeightedSlope.step _ _ N (pairT t x) _ _ p _ _ _ _ _ _ _ _ Nf
    (A+A*two) _ Mt h U E correction.andE₁ correction.andE₂.andE₁ seen signs
    correction.andE₂.andE₂.andE₁ correction.andE₂.andE₂.andE₂.andE₁ correction.andE₂.andE₂.andE₂.andE₂
    near model estimate.andE₁ estimate.andE₂.andE₁ estimate.andE₂.andE₂ twist hsign hstep hE

theorem at_unit (K rb f r R S μ Q d : PTm 1) (ctr : PTm 2)
    (g : Grid) (c : PTm 1) (amplitude : PTm 2) (T P x A B F M V A0 AR t a D Nf Jβ Mt h U E : PTm n) :
    let p := ap3 (stageDemand g c) t (stageK g c T P t x) x
    let z := inst2 ctr t x
    let r₀ := inst1 r x
    let f₀ := inst1 f x
    let Ru := inst1 R x
    let Rt := inst1 S x
    let b₀ := inst1 rb x
    (Γ ⊢[PRAAx] guards K f r R S μ Q d g c T P x A B F M V A0 AR) →
    (Γ ⊢[PRAAx] lt t T) →
    (Γ ⊢[PRAAx] stageObservation (RHContourRealJointStep.weight g amplitude) (argument g) (windows g c)
      degreeProgram (program K rb f r R S μ Q d ctr) t p x) →
    (Γ ⊢[PRAAx] positiveTerms amplitude (largest g c T P x) x) →
    (Γ ⊢[PRAAx] canonical z) →
    (Γ ⊢[PRAAx] polarApart b₀ r₀ Ru Rt z one F) →
    (Γ ⊢[PRAAx] factorsApart Ru (chartOne r₀) one F) →
    (Γ ⊢[PRAAx] factorsApart Rt (chartOne r₀) one F) →
    (Γ ⊢[PRAAx] le one D) →
    (Γ ⊢[PRAAx] le a D) →
    (Γ ⊢[PRAAx] qsub z r₀ ≐ radiusPoint a D) →
    (Γ ⊢[PRAAx] le one Jβ) →
    (Γ ⊢[PRAAx] lower (qsub z b₀) one Jβ) →
    (Γ ⊢[PRAAx] positive f₀) →
    (Γ ⊢[PRAAx] bounded f₀ Nf one) →
    (Γ ⊢[PRAAx] qmul f₀ (reciprocal f₀) ≐ qone) →
    (Γ ⊢[PRAAx] bounded (rootSum Rt (length Rt) z) Mt one) →
    (Γ ⊢[PRAAx] positive h) →
    (Γ ⊢[PRAAx] bounded h U E) →
    (Γ ⊢[PRAAx] le one E) →
    (Γ ⊢[PRAAx] upper (fstT (qmul h (rootSum Ru (length Ru) z))) (fstT (qzero : PTm n))
      ((Nf*(one+(A+A*two)+one)+(Nf*(M*Jβ)+(one+Nf*M))+Mt)*U) E) := by
  intro p z r₀ f₀ Ru Rt b₀ fixed ht seen nonneg center far farU farT
    hD ha axis hJβ barrier hf hNf fInv twist hsign hstep hE
  have modelGuards := fixed.andE₁
  unfold RHContourCorrectionModel.guards at modelGuards
  ipra_rcases modelGuards as ⟨_,_,_,bounds,_,_,_,_,_,_⟩
  exact at_unit_with_radius K rb f r R S μ Q d ctr g c amplitude T P x A B F M V A0 AR t a D Nf Jβ Mt h U E M
    fixed ht seen nonneg center far farU farT hD ha axis hJβ barrier bounds.andE₂.andE₂.andE₁
    bounds.andE₂.andE₂.andE₂ hf hNf fInv twist hsign hstep hE

#print axioms at_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealCorrectedSlope
