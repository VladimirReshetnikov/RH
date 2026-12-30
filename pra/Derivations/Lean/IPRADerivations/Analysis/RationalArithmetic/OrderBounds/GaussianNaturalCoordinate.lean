import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveRealArithmetic
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentedUpper

/-! # Natural lower bounds for rational real coordinates

A sign certificate suffices for the zero bound. For a positive margin,
one unit of slack in the comparison with J+1 leaves the exact bound J.
Neither step needs canonicality of the sampled scalar.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNaturalSampleLower

open_ipra

open GaussianPositiveRealArithmetic (sign numerator natural_representation)
open GaussianRationalNaturalScale (naturalPoint natural_point_represents)
open GaussianRootAlgebra (re_scale re_one)
open RationalArgmin (rationalLE denominator_positive)
open RationalRepresentedUpper (left right to_signed)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalValueBounds (upper)
open LeanProofs.IPRA.IntOrder (slack)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem real_represents (J : PTm n) : Γ ⊢[PRAAx]
    RationalArithmetic.represents (fstT (naturalPoint J)) (ZT.ofNat J) one := by
  refine GaussianRationalHorner.scalar_congr (.eqRefl _) ?_ (.eqRefl _)
    (natural_point_represents J).andE₁
  exact ZT.derive (by simp only [re_scale, re_one, ZT.toZ_ofNat]; ring)

theorem zero_of_sign (b : PTm n) (h : Γ ⊢[PRAAx] sign b) :
    Γ ⊢[PRAAx] rationalLE (fstT (naturalPoint zero)) b := by
  refine GaussianRationalMetric.comparison_of_cleared _ _ _ _ _ _
    (le_refl one) (denominator_positive b) (real_represents zero)
    (natural_representation b h) ?_
  exact le_congr (mul_zero _).eqSymm (.eqRefl _) (zero_le _)

theorem of_succ_upper (J b : PTm n)
    (h : Γ ⊢[PRAAx] upper (fstT (naturalPoint (succ J))) b one one) :
    Γ ⊢[PRAAx] rationalLE (fstT (naturalPoint J)) b := by
  have hb := RationalRepresentations.represents_self (Γ := Γ) b
  have hu := to_signed _ _ _ _ _ _ _ _ (real_represents (succ J)) hb h
  refine RationalArithmetic.order_of_representations _ _ _ _ _ _
    (real_represents J) hb (le_refl one) (denominator_positive b) ?_
  apply zle_of_toZ (slack (left (ZT.ofNat (succ J)) (denominatorOf b) one)
    (right (numeratorOf b) one (denominatorOf b) one one))
  ipra_lc [slack, left, right] zle_toZ hu

#print axioms real_represents
#print axioms zero_of_sign
#print axioms of_succ_upper

end LeanProofs.IPRA.Analysis.GaussianNaturalSampleLower
