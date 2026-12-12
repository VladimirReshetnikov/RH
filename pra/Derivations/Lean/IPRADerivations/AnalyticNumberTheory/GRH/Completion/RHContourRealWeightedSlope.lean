import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealWeightedSign

/-! A stage-independent bound on the real logarithmic-derivative
input of the determinant margin step. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealWeightedSlope

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinitePolePilotTransfer (coefficientRows)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (evaluate qadd qmul qzero)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianPositiveRealArithmetic (positive positiveTerms)
open PositivityBoundAbstract (step_upper upperDen upperNum)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open RationalValueBounds (upper upper_congr upper_mono)
open RHContourRealWeightedSign (root_upper)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- With an error of at most one for the unweighted chart, the
derivative-step cost reads only the fixed weight, correction,
explicit-part and twisted-root-sum bounds. -/
theorem step (W V : PTm 2)
    (N y d Q p G Ψ Hp Hm C Su St A F Mh Mc Mt h U E : PTm n)
    (len : Γ ⊢[PRAAx] length Q ≐ succ d)
    (can : Γ ⊢[PRAAx] canonicalCoefficients Q d (succ d))
    (obs : Γ ⊢[PRAAx] coefficientRows W V N d y Q p)
    (signs : Γ ⊢[PRAAx] positiveTerms W N y)
    (read : Γ ⊢[PRAAx] evaluate Q qzero ≐ qsub G (qsub Hp Hm))
    (headPos : Γ ⊢[PRAAx] positive Hp)
    (headNeg : Γ ⊢[PRAAx] bounded Hm Mh one)
    (model : Γ ⊢[PRAAx] distanceBounded G Ψ one one)
    (weightedModel : Γ ⊢[PRAAx] qmul A Ψ ≐ qadd (qsub St Su) C)
    (hA : Γ ⊢[PRAAx] positive A) (hF : Γ ⊢[PRAAx] bounded A F one)
    (regular : Γ ⊢[PRAAx] bounded C Mc one)
    (twisted : Γ ⊢[PRAAx] bounded St Mt one)
    (stepSign : Γ ⊢[PRAAx] positive h)
    (stepSize : Γ ⊢[PRAAx] bounded h U E)
    (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] upper (fstT (qmul h Su)) (fstT (qzero : PTm n))
      ((F*(one+Mh+one)+Mc+Mt)*U) E := by
  let e := unit p
  let bound := F*(one+Mh+one)+Mc
  have he : Γ ⊢[PRAAx] le one e := unit_positive p
  have up := root_upper W V N y d Q p G Ψ Hp Hm C Su St A F one one Mh one Mc one
    len can obs signs read headPos headNeg model weightedModel hA hF regular
    (le_refl _) (le_refl _) (le_refl _)
  have hDen : Γ ⊢[PRAAx] le one (upperDen e one one one one one) := by
    ipra_pos with [he] using [upperDen]
  have scaled := mul_le_mul_left F he
  have cleared : Γ ⊢[PRAAx] upper (fstT Su) (fstT St) bound one :=
    upper_mono _ _ _ _ bound one hDen up
      (by ipra_le! with [scaled] using [upperNum,upperDen,bound,e])
  exact upper_congr (.eqRefl _) (.eqRefl _) (by unfold bound; ipra_ring) (by ipra_ring)
    (step_upper h Su St bound one Mt one U E (le_refl _) hE stepSign stepSize cleared twisted)

#print axioms step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealWeightedSlope
