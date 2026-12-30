import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianNaturalCoordinate
import IPRADerivations.Analysis.Names.Rates.Order.GaussianNamedRealOrderTransport
import IPRADerivations.Analysis.Names.Arithmetic.GaussianConstantName

/-! # Real lower bounds at every observation of a name

The independent comparison with a constant has two error terms.
Eliminating the constant's error leaves only the observation's own
dyadic error. A margin of one suffices even at precision zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNaturalSampleLower

open_ipra

open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianConstantName (constantF constant_at)
open GaussianNamedPositiveExponentialOrder (positiveSamples positive_at realOrder real_order_at)
open GaussianNamedRealOrderTransport (remove_upper_slack)
open GaussianRationalNaturalScale (naturalPoint)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalValueBounds (upper upper_congr upper_mono_den)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem constant_below_sample (f : PR 2) (a x p : PTm n)
    (h : Γ ⊢[PRAAx] realOrder constantF f a x) :
    Γ ⊢[PRAAx] upper (fstT a) (fstT (ap2 f p x)) one (unit p) := by
  let t := GaussianNamedRealOrderTransport.precision (fstT a) (fstT (ap2 f p x)) (unit p) one
  exact remove_upper_slack _ _ _ _ one
    (upper_congr (congrFst (constant_at t a)) (.eqRefl _) (by ipra_ring) (by ipra_ring)
      (real_order_at constantF f a x t p h))

theorem sample_of_order (f : PR 2) (x J p : PTm n)
    (h : Γ ⊢[PRAAx] realOrder constantF f (naturalPoint (succ J)) x) :
    Γ ⊢[PRAAx] rationalLE (fstT (naturalPoint J)) (fstT (ap2 f p x)) :=
  of_succ_upper _ _ (upper_mono_den (unit_positive p) (unit_positive p)
    (constant_below_sample f _ x p h))

theorem sample_lower (f : PR 2) (x J p : PTm n)
    (hpos : Γ ⊢[PRAAx] positiveSamples f x)
    (hJ : Γ ⊢[PRAAx] (J ≐ zero ⋎ realOrder constantF f (naturalPoint (succ J)) x)) :
    Γ ⊢[PRAAx] rationalLE (fstT (naturalPoint J)) (fstT (ap2 f p x)) := by
  refine .orE hJ ?_ (sample_of_order f x J p Prf.hyp0)
  have e : ((J ≐ zero) :: Γ) ⊢[PRAAx] naturalPoint J ≐ naturalPoint zero := by
    ipra_congr (naturalPoint (var 0) : PTm 1) with [Prf.hyp0]
  exact rationalLE_congr (congrFst e.eqSymm) (.eqRefl _)
    (zero_of_sign _ (positive_at f x p hpos.wk).andE₂)

#print axioms constant_below_sample
#print axioms sample_of_order
#print axioms sample_lower

end LeanProofs.IPRA.Analysis.GaussianNaturalSampleLower
