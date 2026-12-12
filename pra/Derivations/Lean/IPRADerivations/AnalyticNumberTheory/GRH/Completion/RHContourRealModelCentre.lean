import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealModelGerms
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! Read the scheduled regularized model at its centre. The error
bound at the centre uses an arbitrary comparison ratio and places
no extra condition on the truncation degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealModelCentre

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_symmetric distance_radius_mono)
open GaussianRationalHorner (canonical evaluate qzero)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianRationalReciprocal (reciprocal)
open PoleSumChart (polarApart)
open RHContourRealModelGerms (program program_at)
open RHContourRealModelReference (anchor continuedModel)
open ZeroFreeModelChart (zeroFreeBounds centreNum zero_free_chart_zero)
open ZeroFreeModelWeights (reducedList)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem approximate (K rb f r R S μ : PTm 1) (ctr : PTm 2) (t p x F M e : PTm n)
    (hF : Γ ⊢[PRAAx] le one F)
    (center : Γ ⊢[PRAAx] canonical (inst2 ctr t x))
    (far : Γ ⊢[PRAAx] polarApart (inst1 rb x) (inst1 r x) (inst1 R x) (inst1 S x) (inst2 ctr t x) one F)
    (fixed : Γ ⊢[PRAAx] zeroFreeBounds (inst1 K x)
      (anchor (inst1 f x) (inst1 r x) (inst1 R x) (inst1 S x))
      (inst1 R x) (reducedList (qnegative (reciprocal (inst1 f x))) (inst1 r x) (inst1 R x))
      (inst1 S x) (reducedList (reciprocal (inst1 f x)) (inst1 r x) (inst1 S x)) M) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (inst3 (program K rb f r R S μ ctr) t p x) qzero)
      (continuedModel (inst1 K x) (inst1 rb x) (inst1 f x) (inst1 r x)
        (inst1 R x) (inst1 S x) (inst2 ctr t x)) one (unit e) := by
  let A := centreNum (inst1 R x) (inst1 S x) one F one F M
  let J := two+A*unit e
  let d := inst3 ActualScheduleClock.degreeProgram t p x
  have hJ : Γ ⊢[PRAAx] le two J := le_add_right _ _
  have power : Γ ⊢[PRAAx] le J (pw J (succ d)) := by
    ipra_pow_le with [le_trans Common.one_le_two hJ]
  have hD : Γ ⊢[PRAAx] le one ((one*one)*pw J (succ d)) := by ipra_pos with [hJ]
  have bound := zero_free_chart_zero _ _ _ _ _ _ _ _ _ (inst1 μ x) d one F one F M J
    (le_refl _) hF (le_refl _) hF hJ center far far.andE₂.andE₂.andE₂ fixed
  rw [program_at]
  unfold continuedModel
  exact distance_symmetric _ _ _ _ (unit_positive e)
    (distance_radius_mono _ _ _ _ _ _ hD (unit_positive e)
      (by ipra_le! with [power] using [J,A]) bound)

#print axioms approximate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealModelCentre
