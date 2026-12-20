import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRadiusBounds
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSum

/-! For a shared positive denominator, Gaussian addition of scaled
nonnegative numerators is the exact integer fold on those numerators. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.GaussianCommonDenominatorSum

open_ipra
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint radius_congr)
open GaussianNaturalFraction (radius_add_same)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalFiniteSum (sum subst_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def radiusData (a F x : PTm n) : PTm n := pairT a (pairT F x)

ipra_subst radiusData [subst_pairT]

def radiusBody (f : PTm 2) : PTm 2 :=
  let x := var 1
  radiusPoint (fstT x*inst2 f (var 0) (sndT (sndT x))) (fstT (sndT x))

theorem radius_body_at (f : PTm 2) (a F x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (radiusBody f) i (radiusData a F x) ≐ radiusPoint (a*inst2 f i x) F := by
  let y := radiusData a F x
  have r : Γ ⊢[PRAAx] sndT y ≐ pairT F x := snd_pair _ _
  have l : Γ ⊢[PRAAx] fstT y ≐ a := fst_pair _ _
  change Γ ⊢[PRAAx] Syn.subst ![i,y]
    (radiusPoint (fstT (var 1)*inst2 f (var 0) (sndT (sndT (var 1)))) (fstT (sndT (var 1)))) ≐ _
  simp only [subst_radiusPoint,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,PTm.subst_mul]
  exact radius_congr (congrMul l (congrInst2 f (.eqRefl i) ((congrSnd r).eqTrans (snd_pair _ _))))
    ((congrFst r).eqTrans (fst_pair _ _))

export GaussianRadiusBounds (zero_radius)

/-- Exact conversion of a complete Gaussian sum into its supplied
scaled natural numerator. -/
theorem radius_sum (f : PTm 2) (a F x N : PTm n) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] sum (radiusBody f) N (radiusData a F x) ≐ radiusPoint (a*ap2 (sumF f) N x) F := by
  let P : Fm PTm (n+1) :=
    sum (radiusBody f) (var 0) (radiusData (Syn.shift a) (Syn.shift F) (Syn.shift x)) ≐
      radiusPoint (Syn.shift a * ap2 (sumF f) (var 0) (Syn.shift x)) (Syn.shift F)
  ipra_qfind_at N with P [P,subst_sum,subst_radiusData,subst_radiusPoint,subst_ap2,PTm.subst_mul]
  · exact (GaussianRationalFiniteSum.sum_zero _ _).eqTrans
      ((radius_congr ((congrMul (.eqRefl a) (LeanProofs.IPRA.sum_zero f x)).eqTrans (mul_zero a))
        (.eqRefl F)).eqTrans (zero_radius F hF)).eqSymm
  · ipra_step [ih] with [hF] using [P,subst_sum,subst_radiusData,subst_radiusPoint,subst_ap2]
    refine (GaussianRationalFiniteSum.sum_succ _ _ _).eqTrans
      ((qadd_congr ih (radius_body_at f _ _ _ _)).eqTrans
        ((radius_add_same _ _ _ hF).eqTrans (radius_congr ?_ (.eqRefl _))))
    exact (mul_add _ _ _).eqSymm.eqTrans
      (congrMul (.eqRefl _) (LeanProofs.IPRA.sum_succ f _ _).eqSymm)

#print axioms radius_sum

/-! When the multiplier is one the body need only store the denominator
and the argument. Both orders of the two fields occur in existing sums. -/

namespace Unscaled

def radiusBody (w : PTm 2) : PTm 2 :=
  radiusPoint (inst2 w (var 0) (sndT (var 1))) (fstT (var 1))

theorem radius_body_at (w : PTm 2) (F x d : PTm n) :
    Γ ⊢[PRAAx] inst2 (radiusBody w) d (pairT F x) ≐ radiusPoint (inst2 w d x) F := by
  change Γ ⊢[PRAAx] Syn.subst ![d,pairT F x]
    (radiusPoint (inst2 w (var 0) (sndT (var 1))) (fstT (var 1))) ≐ _
  simp only [subst_radiusPoint,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact radius_congr (congrInst2 w (.eqRefl _) (snd_pair F x)) (fst_pair F x)

/-- At a common positive denominator, the Gaussian sum is exactly the
image of the natural numerator sum. -/
theorem sum_at_common_scale (w : PTm 2) (N F x : PTm n) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] sum (radiusBody w) N (pairT F x) ≐ radiusPoint (ap2 (sumF w) N x) F := by
  refine (GaussianRationalFiniteSum.sum_congr_bounded (radiusBody w) (GaussianCommonDenominatorSum.radiusBody w)
    N (pairT F x) (GaussianCommonDenominatorSum.radiusData one F x) ?_).eqTrans
    ((GaussianCommonDenominatorSum.radius_sum w one F x N hF).eqTrans (radius_congr (one_mul _) (.eqRefl _)))
  ipra_enter [_hi] using [GaussianCommonDenominatorSum.subst_radiusData, subst_pairT]
  let i : PTm (n+1) := var 0
  exact (radius_body_at w (Syn.shift F) (Syn.shift x) i).eqTrans
    ((radius_congr (one_mul (inst2 w i (Syn.shift x))).eqSymm (.eqRefl _)).eqTrans
      (GaussianCommonDenominatorSum.radius_body_at w one (Syn.shift F) (Syn.shift x) i).eqSymm)

end Unscaled

def normalizedBody (f : PTm 2) : PTm 2 :=
  radiusPoint (inst2 f (var 0) (fstT (var 1))) (sndT (var 1))

theorem normalized_body_at (f : PTm 2) (x D i : PTm n) : Γ ⊢[PRAAx]
    inst2 (normalizedBody f) i (pairT x D) ≐ radiusPoint (inst2 f i x) D := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT x D] (normalizedBody f) ≐ _
  simp only [normalizedBody,subst_radiusPoint,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact radius_congr (congrInst2 f (.eqRefl _) (fst_pair x D)) (snd_pair x D)

/-- A literal natural sum at a fixed positive denominator is the
Gaussian sum of its radius points at that denominator. -/
theorem normalize_natural_sum (f : PTm 2) (N x D : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] sum (normalizedBody f) N (pairT x D) ≐ radiusPoint (ap2 (sumF f) N x) D := by
  refine (GaussianRationalFiniteSum.sum_congr_bounded (normalizedBody f) (Unscaled.radiusBody f)
    N (pairT x D) (pairT D x) ?_).eqTrans (Unscaled.sum_at_common_scale f N D x hd)
  ipra_enter [_hi] using [subst_pairT]
  exact (normalized_body_at f (Syn.shift x) (Syn.shift D) (var 0)).eqTrans
    (Unscaled.radius_body_at f (Syn.shift D) (Syn.shift x) (var 0)).eqSymm

#print axioms Unscaled.sum_at_common_scale
#print axioms normalize_natural_sum

end LeanProofs.IPRA.Analysis.GaussianCommonDenominatorSum
