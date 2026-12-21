import IPRADerivations.Core.Chain
import IPRADerivations.Core.OffsetOrder
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius
import IPRADerivations.Analysis.Polynomials.Products.RationalIntegralBuffers
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianScalarDifferenceEmbedding

/-! # Separation of rational codes and local integrality

A canonical rational inside a radius strictly below the reciprocal
of its denominator is zero. Apply this to the difference of two
canonical rationals to identify them from a common approximation.
In particular a nearby witness with denominator prime to `p` certifies
integrality at `p`. -/

set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.RationalProximity

open_ipra
open GaussianRationalDistanceOrder (distance_triangle_same distance_symmetric)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianScalarDifferenceEmbedding (embed_difference)
open RationalArgmin (denominator_positive)
open RationalArithmetic (add_guard product_denominator_positive)
open RationalRepresentations (represents_self represents_negative represents_add)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open RationalIntegerNormalization (positive_form)
open RationalDeterminantPrimeIntegral (integral)
open RationalDivision (add_subtract_cancel add_zero_left rationalEq_zero_of_zabs_eq_zero)
open RationalGaussianEmbedding (embed bounded_embed_iff rational_cross scalarZero)
open RationalNormalForm (wellFormed well_formed_unique normalize_fixed_point normalize_well_formed)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem exact_small (q B D : PTm n) (hq : Γ ⊢[PRAAx] wellFormed q)
    (h : Γ ⊢[PRAAx] bounded (embed q) B D) (pay : Γ ⊢[PRAAx] lt (B*denominatorOf q) D) :
    Γ ⊢[PRAAx] q ≐ scalarZero := by
  have hd := le_trans (Common.one_le_succ _) pay
  have u := lt_of_le_of_lt ((bounded_embed_iff q B hd).iffMp h) pay
  have e := Order.eq_zero_of_lt_one
    (Order.lt_of_mul_lt_mul_right (lt_congr (.eqRefl _) (one_mul D).eqSymm u))
  exact well_formed_unique q scalarZero hq (normalize_well_formed _ _ (le_refl one))
    (rational_cross _ _ (rationalEq_zero_of_zabs_eq_zero e))

def difference (x y : PTm n) := RationalArithmetic.add x (RationalArithmetic.negative y)

/-- The reduced denominator of a difference divides the product of the
original denominators, even if the input codes were unreduced. -/
theorem denominator_divides (x y : PTm n) :
    Γ ⊢[PRAAx] dvd (denominatorOf (difference x y)) (denominatorOf x * denominatorOf y) :=
  RationalNormalForm.denominator_dvd _ _ _ (add_guard _ _)
    (represents_add _ _ _ _ _ _ (represents_self x) (represents_negative _ _ _ (represents_self y)))

theorem denominator_bound (x y : PTm n) :
    Γ ⊢[PRAAx] le (denominatorOf (difference x y)) (denominatorOf x * denominatorOf y) :=
  dvd_le' (positive_form (denominator_positive _)) (denominator_divides x y)
    (positive_form (product_denominator_positive x y))

theorem unique (x y M D : PTm n) (hx : Γ ⊢[PRAAx] wellFormed x) (hy : Γ ⊢[PRAAx] wellFormed y)
    (h : Γ ⊢[PRAAx] distanceBounded (embed x) (embed y) M D)
    (pay : Γ ⊢[PRAAx] lt (M * (denominatorOf x * denominatorOf y)) D) :
    Γ ⊢[PRAAx] x ≐ y := by
  have a := exact_small (difference x y) M D (add_guard _ _)
    (bound_congr (embed_difference x y).eqSymm (.eqRefl _) (.eqRefl _) h)
    (lt_of_le_of_lt (mul_le_mul_left _ (denominator_bound x y)) pay)
  exact ipra_chain [(normalize_fixed_point x hx).eqSymm, (add_subtract_cancel x y).eqSymm,
    RationalAlgebra.add_congr a (.eqRefl y), add_zero_left y, normalize_fixed_point y hy]

def nearby (p z R D : PTm n) := Fm.ex (wellFormed (var 0) ⋏ integral (Syn.shift p) (var 0) ⋏
  le (denominatorOf (var 0)) (Syn.shift R) ⋏
  distanceBounded (Syn.shift z) (embed (var 0)) one (Syn.shift D))
ipra_subst nearby [Syn.subst_shift,Syn.shift_subst,RationalDeterminantPrimeIntegral.subst_integral]

theorem integral_of_nearby (p x z M R D : PTm n) (hx : Γ ⊢[PRAAx] wellFormed x)
    (hr : Γ ⊢[PRAAx] le (denominatorOf x) R)
    (h : Γ ⊢[PRAAx] distanceBounded z (embed x) M D)
    (pay : Γ ⊢[PRAAx] lt ((M+one)*(R*R)) D) (w : Γ ⊢[PRAAx] nearby p z R D) :
    Γ ⊢[PRAAx] integral p x := by
  have hD := le_trans (Common.one_le_succ _) pay
  have f := distance_symmetric _ _ _ _ hD h
  unfold nearby at w
  ipra_obtain a := w with [hx,hr,pay,hD,f] using [RationalDeterminantPrimeIntegral.subst_integral]
  have u := distance_triangle_same _ _ _ _ _ _ hD f a.andE₂.andE₂.andE₂
  have e := unique _ _ _ _ hx a.andE₁ u (lt_of_le_of_lt
    (mul_le_mul_left _ (Common.mul_le_mul hr a.andE₂.andE₂.andE₁)) pay)
  exact RationalIntegralBuffers.transfer _ e a.andE₂.andE₁

#print axioms denominator_divides
#print axioms exact_small
#print axioms unique
#print axioms integral_of_nearby

end LeanProofs.IPRA.Analysis.RationalProximity
