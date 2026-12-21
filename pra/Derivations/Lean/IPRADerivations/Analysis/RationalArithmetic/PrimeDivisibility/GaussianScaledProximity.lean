import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalProximity
import IPRADerivations.Analysis.RationalArithmetic.Grids.GaussianRationalNearestInteger
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalFraction
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianProductCancellation
import IPRADerivations.Analysis.RationalArithmetic.Scaling.GaussianRationalDivisionByNatural
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower
import IPRADerivations.Core.LogicTactics

/-! # Reading prime-integral rationals from scaled observations

Multiplying by a positive integer `J` and then by its reciprocal
recovers the original canonical point. If the scaled point lies near
an integer, division by `J` gives a nearby rational of denominator
at most `J`. When `p` does not divide `J`, this witness is integral
at `p`. -/

set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.GaussianScaledProximity

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open ComplexLogarithmRemainder (oneCode)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner
  (canonical ofGaussian ofGaussian_represents qmul qmul_canonical qmul_represents canonical_unique represents_congr)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalNearestInteger (nearInteger attained nearest)
open GaussianRationalDistanceOrder (distance_triangle_same)
open RationalSignedInteger (normalize_one)
open GaussianRationalRoundedPower (multiply_distance_bound)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRootAlgebra (equal_of_values re_mul im_mul re_one im_one)
open RationalDeterminantPrimeIntegral (integral_normalize)
open RationalGaussianEmbedding (embed embed_canonical embed_from_representation)
open RationalIntegerNormalization (normalize normalize_preserves_value normalize_unit_denominator)
open RationalNormalForm (normalize_denominator_le normalize_well_formed)
open RationalProximity (nearby)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factor (d : PTm n) := ofGaussian oneCode d
ipra_subst factor

theorem unit (d : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] bounded (factor d) one one :=
  GaussianCoefficientNameBounds.bounded_radius_mono_den (le_refl one) hd
    (GaussianRationalDivisionByNatural.inverse_bound d hd)

theorem divide (d : PTm n) (a : ZT n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] qmul (factor d) (embed (normalize a one)) ≐ embed (normalize a d) := by
  refine canonical_unique _ _ _ _ (qmul_canonical _ _) (embed_canonical _) hd ?_
    (embed_from_representation _ _ _ (normalize_preserves_value a d hd))
  refine represents_congr (.eqRefl _) ?_ (Common.mul_one_right _)
    (qmul_represents _ _ _ _ _ _ hd (le_refl one) (ofGaussian_represents _ _ hd)
      (embed_from_representation _ _ _ (normalize_preserves_value a one (le_refl one))))
  apply equal_of_values <;> simp only [re_mul,im_mul,re_one,im_one] <;> ring

def scaled (J z : PTm n) := qmul (embed (normalize (ZT.ofNat J) one)) z

ipra_subst scaled

theorem cancel (J z : PTm n) (hJ : Γ ⊢[PRAAx] le one J) (hz : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] qmul (factor J) (scaled J z) ≐ z := by
  have e := GaussianNaturalFraction.fraction_embedding J one (Γ := Γ) (le_refl one)
  exact (qmul_congr (.eqRefl (factor J)) (qmul_congr e (.eqRefl z))).eqTrans
    (GaussianProductCancellation.divide_natural hJ hz)

theorem from_signed (p z J R D : PTm n) (a : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hJ : Γ ⊢[PRAAx] le one J)
    (hu : Γ ⊢[PRAAx] neg (dvd p J)) (hr : Γ ⊢[PRAAx] le J R)
    (hD : Γ ⊢[PRAAx] le one D) (hz : Γ ⊢[PRAAx] canonical z)
    (w : Γ ⊢[PRAAx] distanceBounded (scaled J z) (embed (normalize a one)) one D) :
    Γ ⊢[PRAAx] nearby p z R D := by
  have u := distance_congr (cancel _ _ hJ hz) (divide J a hJ) (.eqRefl _) (.eqRefl _)
    (multiply_distance_bound _ _ _ _ _ hD (unit _ hJ) w)
  refine .exI (normalize a J) ?_
  simpa [RationalDeterminantPrimeIntegral.subst_integral,one] using
    Prf.andI (normalize_well_formed a J hJ) (Prf.andI (integral_normalize p J a hp hJ hu)
      (Prf.andI (le_trans (normalize_denominator_le a J hJ) hr) u))

theorem from_integer (p z J R D : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hJ : Γ ⊢[PRAAx] le one J)
    (hu : Γ ⊢[PRAAx] neg (dvd p J)) (hr : Γ ⊢[PRAAx] le J R)
    (hD : Γ ⊢[PRAAx] le one D) (hz : Γ ⊢[PRAAx] canonical z)
    (w : Γ ⊢[PRAAx] nearInteger (scaled J z) D) :
    Γ ⊢[PRAAx] nearby p z R D :=
  from_signed _ _ _ _ _ _ hp hJ hu hr hD hz (attained w)

theorem unique_integer {x M D : PTm n} (a : ZT n)
    (hx : Γ ⊢[PRAAx] RationalNormalForm.wellFormed x)
    (h : Γ ⊢[PRAAx] distanceBounded (embed x) (embed (normalize a one)) M D)
    (pay : Γ ⊢[PRAAx] lt (M * denominatorOf x) D) :
    Γ ⊢[PRAAx] x ≐ normalize a one :=
  RationalProximity.unique _ _ _ _ hx (normalize_well_formed _ _ (le_refl _)) h
    (lt_congr (congrMul (.eqRefl _) ((congrMul (.eqRefl _) (normalize_unit_denominator a)).eqTrans
      (Common.mul_one_right _))).eqSymm (.eqRefl _) pay)

/-- If the sum of the error radii is less than the reciprocal denominator,
rounding the observation recovers the original reduced rational exactly. -/
theorem recover_of_gap (x z M D : PTm n) (hx : Γ ⊢[PRAAx] RationalNormalForm.wellFormed x)
    (pay : Γ ⊢[PRAAx] lt ((M+one) * denominatorOf x) D)
    (e : Γ ⊢[PRAAx] distanceBounded (embed x) z M D) (w : Γ ⊢[PRAAx] nearInteger z D) :
    Γ ⊢[PRAAx] x ≐ RationalIntegerNormalization.integerCode (nearest z) := by
  have b := distance_triangle_same _ _ _ _ _ _ (le_trans (Common.one_le_succ _) pay) e (attained w)
  exact (unique_integer _ hx b pay).eqTrans (normalize_one _)

@[deprecated_arg hD _hD (since := "2026-12-21")]
theorem recover (x z M D : PTm n) (hx : Γ ⊢[PRAAx] RationalNormalForm.wellFormed x)
    (_hD : Γ ⊢[PRAAx] le (num 4) D)
    (pay : Γ ⊢[PRAAx] lt ((M+one) * denominatorOf x) D)
    (e : Γ ⊢[PRAAx] distanceBounded (embed x) z M D) (w : Γ ⊢[PRAAx] nearInteger z D) :
    Γ ⊢[PRAAx] x ≐ RationalIntegerNormalization.integerCode (nearest z) :=
  recover_of_gap x z M D hx pay e w

theorem integer_gap (x R : PTm n)
    (hx : Γ ⊢[PRAAx] RationalNormalForm.wellFormed x)
    (d : Γ ⊢[PRAAx] le (denominatorOf x) R)
    (w : Γ ⊢[PRAAx] nearInteger (embed x) (succ R)) :
    Γ ⊢[PRAAx] denominatorOf x ≐ one := by
  have e := unique_integer _ hx (attained w) (Order.succ_le_succ (le_congr (one_mul _).eqSymm (.eqRefl _) d))
  exact (congrSucc (congrSnd e)).eqTrans (normalize_unit_denominator _)

#print axioms recover
#print axioms integer_gap
#print axioms from_integer
#print axioms cancel

end LeanProofs.IPRA.Analysis.GaussianScaledProximity
