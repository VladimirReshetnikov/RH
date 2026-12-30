import IPRADerivations.Analysis.Names.Order.GaussianNaturalSampleLower

/-! # Certifying real order at precision zero

When the first observed real component is at least J+1, regularity
pays for the entire error of this observation. Only the error of the
independently chosen second observation remains. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNaturalSampleLower

open_ipra

open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianConstantName (constantF constant_at)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNamedPositiveExponentialOrder (realOrder scalar_coordinate_distance)
open GaussianRationalNaturalScale (naturalPoint)
open RationalArgmin (rationalLE)
open RationalRepresentedUpper (left right to_signed from_signed)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalValueBounds (upper upper_of_radius upper_congr upper_order_left upper_mono)
open LeanProofs.IPRA.IntOrder (slack)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem remove_succ_error (J b A B : PTm n)
    (h : Γ ⊢[PRAAx] upper (fstT (naturalPoint (succ J))) b (A+B) B) :
    Γ ⊢[PRAAx] upper (fstT (naturalPoint J)) b A B := by
  have hb := RationalRepresentations.represents_self (Γ := Γ) b
  have hu := to_signed _ _ _ _ _ _ _ _ (real_represents (succ J)) hb h
  refine from_signed _ _ _ _ _ _ _ _ (le_refl one) (RationalArgmin.denominator_positive b)
    (real_represents J) hb ?_
  apply zle_of_toZ (slack (left (ZT.ofNat (succ J)) (denominatorOf b) B)
    (right (numeratorOf b) one (denominatorOf b) (A+B) B))
  ipra_lc [slack, left, right] zle_toZ hu

theorem lower_of_initial (f : PR 2) (x J p : PTm n) (hf : Γ ⊢[PRAAx] pointCN f x)
    (h0 : Γ ⊢[PRAAx] rationalLE (fstT (naturalPoint (succ J))) (fstT (ap2 f zero x))) :
    Γ ⊢[PRAAx] upper (fstT (naturalPoint J)) (fstT (ap2 f p x)) one (unit p) := by
  have hd := GaussianRationalHorner.positive_product (Γ := Γ) _ _ (unit_positive zero) (unit_positive p)
  have dist := scalar_coordinate_distance _ _ _ _ hd (GaussianNameEquivalence.point_at f x zero p hf)
  have first := upper_order_left _ _ _ _ _ h0 (upper_of_radius _ _ _ _ dist)
  have e : Γ ⊢[PRAAx] unit zero ≐ one := pw_zero _
  exact remove_succ_error _ _ _ _ (upper_congr (.eqRefl _) (.eqRefl _) (congrAdd e (.eqRefl _))
    ((congrMul e (.eqRefl _)).eqTrans (one_mul _)) first)

theorem order_of_initial (f : PR 2) (x J : PTm n) (hf : Γ ⊢[PRAAx] pointCN f x)
    (h0 : Γ ⊢[PRAAx] rationalLE (fstT (naturalPoint (succ J))) (fstT (ap2 f zero x))) :
    Γ ⊢[PRAAx] realOrder constantF f (naturalPoint J) x := by
  ipra_enter with [hf,h0] using [GaussianRationalNaturalScale.subst_naturalPoint,
    RationalArgmin.subst_rationalLE]
  have h := lower_of_initial f _ _ (var 0) hf h0
  refine upper_mono _ _ _ _ _ _ (unit_positive (var 0))
    (upper_congr (congrFst (constant_at (var 1) _)).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) h) ?_
  exact le_congr (one_mul _).eqSymm (.eqRefl _) (mul_le_mul_right _ (le_add_right _ _))

#print axioms remove_succ_error
#print axioms lower_of_initial
#print axioms order_of_initial

end LeanProofs.IPRA.Analysis.GaussianNaturalSampleLower
