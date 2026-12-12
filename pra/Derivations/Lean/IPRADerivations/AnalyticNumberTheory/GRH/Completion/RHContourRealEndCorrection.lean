import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealEndValue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourCorrectionCentre

/-! Bound the last corrected value using the root sums, the fixed
separation and the finite prefix allowance. The intermediate disk
budget B does not occur in the resulting bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealEndValue

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ActualScheduleClock (degreeProgram)
open GaussianCoefficientNameBounds (unit_positive)
open GaussianRationalDistanceOrder (distance_radius_mono_den norm_from_distance_same)
open GaussianRationalHorner (canonical evaluate qzero)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalReciprocal (bound_congr reciprocal)
open GaussianRationalRootLogDerivative (rootSum)
open PoleSumChart (polarApart)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open RHContourCorrectionPath (guards program)
open RHContourRealModelCentre (approximate)
open TubeMarksNodes (factorsApart)
open WeightedContourTables (chartOne)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def allowance (F M U V A : PTm n) := one + cost F M U V + (A+A*two)

theorem corrected (K rb f r R S μ Q d : PTm 1) (ctr : PTm 2) (g : Grid) (c : PTm 1)
    (T P x A B F M D A0 AR U V : PTm n)
    (fixed : Γ ⊢[PRAAx] guards K f r R S μ Q d g c T P x A B F M D A0 AR)
    (hf : Γ ⊢[PRAAx] bounded (reciprocal (inst1 f x)) one one)
    (hR : Γ ⊢[PRAAx] factorsApart (inst1 R x) (chartOne (inst1 r x)) one F)
    (hS : Γ ⊢[PRAAx] factorsApart (inst1 S x) (chartOne (inst1 r x)) one F) :
    let z := inst2 ctr T x
    let Z := inst3 (program K rb f r R S μ Q d ctr) T P x
    let e := inst3 degreeProgram T P x
    (Γ ⊢[PRAAx] canonical z) →
    (Γ ⊢[PRAAx] polarApart (inst1 rb x) (inst1 r x) (inst1 R x) (inst1 S x) z one F) →
    (Γ ⊢[PRAAx] lower (qsub z (chartOne (inst1 r x))) one F) →
    (Γ ⊢[PRAAx] bounded (rootSum (inst1 R x) (length (inst1 R x)) z) U one) →
    (Γ ⊢[PRAAx] bounded (rootSum (inst1 S x) (length (inst1 S x)) z) V one) →
    (Γ ⊢[PRAAx] length Z ≐ succ e ⋏ canonicalCoefficients Z e (succ e) ⋏
      bounded (evaluate Z qzero) (allowance F M U V A) one) := by
  intro z Z e center far h1 hu hv
  ipra_rcases RHContourCorrectionCentre.last K rb f r R S μ Q d ctr g c T P x A B F M D A0 AR fixed
    as ⟨len,can,read,_,small⟩
  have inputs := fixed.andE₁
  have hF := inputs.andE₁
  have bounds := inputs.andE₂.andE₂.andE₂.andE₁
  have value := model _ _ _ _ _ _ _ F M U V hF hf far h1 hR hS bounds hu hv
  have close := approximate K rb f r R S μ ctr T P x F M P hF center far bounds
  have size := norm_from_distance_same (le_refl _)
    (distance_radius_mono_den (le_refl _) (unit_positive P) close) value
  refine .andI len (.andI can (bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) ?_))
  ipra_bound_arith with [size,small] using [allowance]

#print axioms corrected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealEndValue
