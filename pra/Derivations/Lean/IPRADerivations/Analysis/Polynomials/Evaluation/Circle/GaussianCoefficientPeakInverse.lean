import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianCoefficientPeak

/-! # A bounded reciprocal from a polynomial approximation to a square

The unknown need only be approximated after taking its squared
magnitude and multiplying by a unit phase. The selected point is
computed from the polynomial alone. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianCoefficientPeak

open_ipra

open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianRationalConjugation (point point_bound)
open GaussianRationalHorner (qmul evaluate)
open GaussianRationalLowerBounds (lower inverse_bound reciprocal_identity_of_lower)
open GaussianRationalLowerOrder (lower_upper_order)
open GaussianRationalMetric (qnormSq squaredTolerance bounded distanceBounded)
open GaussianRationalPowerAlgebra (unit_bounded unit_power)
open GaussianRationalReciprocal (power reciprocal bounded_product bounded_product_one_left)
open GaussianRationalSyntheticDivision (qone)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem lower_of_square {p v a b r t : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (ht : Γ ⊢[PRAAx] le one t)
    (gap : Γ ⊢[PRAAx] lt (one*(a*a)*t) (r*(b*b))) (hp : Γ ⊢[PRAAx] bounded p one one)
    (large : Γ ⊢[PRAAx] lower (qmul p (qmul v (point v))) r t) :
    Γ ⊢[PRAAx] lower v a b := by
  ipra_cases (RationalArgmin.total (qnormSq v) (squaredTolerance a b)) as [small,enough]
    with [hb,ht,gap,hp,large]
  · have pos := Common.one_le_mul _ _ hb hb
    have sq := bounded_product v (point v) a b a b hb hb small (point_bound _ _ _ hb small)
    have cap := bounded_product_one_left pos hp sq
    exact le_lt_absurd _ (lower_upper_order _ _ _ _ _ ht pos large cap) gap
  · exact enough

def testPoint (C d e : PTm n) := node C d e (num 3) (num 4)
ipra_subst testPoint

theorem square_peak (C d e v : PTm n)
    (hc : Γ ⊢[PRAAx] length C ≐ succ d) (he : Γ ⊢[PRAAx] lt e (succ d))
    (h : Γ ⊢[PRAAx] coefficient C d e ≐ qone) :
    let z := testPoint C d e
    (Γ ⊢[PRAAx] distanceBounded (evaluate C z) (qmul (power z e) (qmul v (point v))) one (num 4)) →
    (Γ ⊢[PRAAx] lower v one two) := by
  intro z err
  have unit := (node_unit (Γ := Γ) C d e (num 3) (num 4)).andE₂
  refine lower_of_square Common.one_le_two (Common.one_le_succ (num 3)) ?_
    (unit_bounded _ (unit_power _ e unit)) (perturbed_peak C d e _ hc he h err)
  exact le_of_eq_add (d := num 3) (by ipra_ring)

theorem peak_inverse (C d e v : PTm n)
    (hc : Γ ⊢[PRAAx] length C ≐ succ d) (he : Γ ⊢[PRAAx] lt e (succ d))
    (h : Γ ⊢[PRAAx] coefficient C d e ≐ qone) :
    let z := testPoint C d e
    (Γ ⊢[PRAAx] distanceBounded (evaluate C z) (qmul (power z e) (qmul v (point v))) one (num 4)) →
    (Γ ⊢[PRAAx] qmul v (reciprocal v) ≐ qone ⋏ bounded (reciprocal v) two one) := by
  intro z err
  have low := square_peak C d e v hc he h err
  exact .andI (reciprocal_identity_of_lower v _ _ (le_refl _) Common.one_le_two low)
    (inverse_bound v _ _ (le_refl _) Common.one_le_two low)

#print axioms lower_of_square
#print axioms square_peak
#print axioms peak_inverse

end LeanProofs.IPRA.Analysis.GaussianCoefficientPeak
