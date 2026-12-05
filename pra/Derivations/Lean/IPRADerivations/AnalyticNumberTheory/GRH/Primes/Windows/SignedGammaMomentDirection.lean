import IPRADerivations.Analysis.Polynomials.RootFinding.DominantTerms.DirectionSelection.GaussianDominantPairAlgebra
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalQuotientPerturbation
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalDistanceOrder
import IPRADerivations.Foundations.GapDecision
import IPRADerivations.Analysis.Barnes.HeadProducts.Factors.GaussianBarnesCanonicalFactorApartness

/-! A paid local Taylor comparison gives the directional inequalities
between the actual natural moment components required by the window. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaMomentDirection

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_sq)
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.Probability.MedianWeighted (le_add_ad)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalLowerBounds (cancel_bounded_product lower)
open GaussianRationalMetric (bounded bounded_difference_iff distanceBounded qsub qsub_canonical)
open GaussianBarnesCanonicalFactorApartness (power_lower)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr power qone)
open ComplexLogarithmRemainder (normSq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem moment_difference_norm (p m : PTm n) :
    Γ ⊢[PRAAx] normSq (GaussianRootAlgebra.sub (radiusNumerator p) (radiusNumerator m)) ≐
      ad p m*ad p m := by
  have abs : Γ ⊢[PRAAx] zabs (ZT.ofNat p-ZT.ofNat m) ≐ ad p m :=
    zabs_congr (Γ := Γ) (u := ZT.ofNat p-ZT.ofNat m) (v := ⟨p,m⟩) (by rw [ZT.toZ_sub,ZT.toZ_ofNat,ZT.toZ_ofNat]; rfl)
  let d := ZT.ofNat p-ZT.ofNat m
  have raw : Γ ⊢[PRAAx] normSq (GaussianRootAlgebra.sub (radiusNumerator p) (radiusNumerator m)) ≐
      zabs d*zabs d := by
    apply deriveNat
    rw [ComplexLogarithmRemainder.normSq_eval,zabs_sq]
    simp only [d,GaussianRootAlgebra.re_sub,GaussianRootAlgebra.im_sub,radiusNumerator,
      ComplexLogarithmRemainder.eval_re_code,ComplexLogarithmRemainder.eval_im_code,ZT.toZ_ofNat,ZT.toZ_sub]
    ipra_simps
    ring
  exact raw.eqTrans (congrMul abs abs)

/-- Read a distance bound on the two embedded natural moments as an
integer comparison after clearing the common denominator. -/
theorem integer_direction (p m E Q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] distanceBounded (radiusPoint p one) (radiusPoint m one) E Q) :
    Γ ⊢[PRAAx] le (Q*p) (Q*m+E) := by
  have clear := (bounded_difference_iff (radiusPoint p one) (radiusPoint m one)
    (radiusNumerator p) (radiusNumerator m) one E Q (le_refl one) hQ
    (radius_represents p one (le_refl one)) (radius_represents m one (le_refl one))).iffMp h
  have square : Γ ⊢[PRAAx] le ((Q*ad p m)*(Q*ad p m)) (E*E) :=
    le_congr ((congrMul (.eqRefl _) (moment_difference_norm p m)).eqTrans (by ipra_ring))
      (by ipra_ring) clear
  have small := nat_sqrt_mono square
  have first : Γ ⊢[PRAAx] le (Q*p) (Q*m+Q*ad p m) :=
    le_congr (.eqRefl _) (mul_add Q m (ad p m)) (mul_le_mul_left Q (le_add_ad p m))
  exact le_trans first (add_le_add_left (Q*m) small)

/-- Pay the local Taylor norm and the finite-difference error, cancel the
exact scaling factor using its inverse allowance, and obtain both
directional inequalities at the specified natural budget. -/
theorem moment_directions_of_scaled_comparison (p m R V E Q C H D B : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hH : Γ ⊢[PRAAx] le one H) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lower R one D)
    (hnear : Γ ⊢[PRAAx] distanceBounded
      (qmul R (qsub (radiusPoint p one) (radiusPoint m one))) V E Q)
    (hvalue : Γ ⊢[PRAAx] bounded V C H)
    (hpay : Γ ⊢[PRAAx] le ((E*H+C*Q)*D) ((Q*H)*B)) :
    Γ ⊢[PRAAx] le p (m+B) ⋏ le m (p+B) := by
  let d := qsub (radiusPoint p one) (radiusPoint m one)
  let A := (E*H+C*Q)*D
  let J := Q*H
  have hJ : Γ ⊢[PRAAx] le one J := positive_product Q H hQ hH
  have norm := GaussianReconstructionRoots.norm_from_distance (qmul R d) V E Q C H hQ hH hnear hvalue
  have cancelled : Γ ⊢[PRAAx] distanceBounded (radiusPoint p one) (radiusPoint m one) A J :=
    cancel_bounded_product d R (E*H+C*Q) J D (qsub_canonical _ _) hJ hD hR
      (bound_congr (qmul_commutative R d) (.eqRefl _) (.eqRefl _) norm)
  have paid : Γ ⊢[PRAAx] le A (J*B) := hpay
  have directional (a b : PTm n)
      (h : Γ ⊢[PRAAx] distanceBounded (radiusPoint a one) (radiusPoint b one) A J) :
      Γ ⊢[PRAAx] le a (b+B) :=
    Common.mul_cancel_le hJ (le_congr (.eqRefl _) (mul_add J b B).eqSymm
      (le_trans (integer_direction a b A J hJ h) (add_le_add_left (J*b) paid)))
  exact .andI (directional p m cancelled)
    (directional m p (distance_symmetric _ _ _ _ hJ cancelled))

/-- The exact geometric-to-physical step ratio has inverse allowance
2F. After the order-K forward difference its allowance is (2F)^K. -/
theorem moment_directions_at_rate_step (p m u h K F V E Q C H B : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hH : Γ ⊢[PRAAx] le one H) (hF : Γ ⊢[PRAAx] le one F)
    (hrate : Γ ⊢[PRAAx] lower (quotient (qsub u qone) h) one (two*F))
    (hnear : Γ ⊢[PRAAx] distanceBounded
      (qmul (power (quotient (qsub u qone) h) K) (qsub (radiusPoint p one) (radiusPoint m one))) V E Q)
    (hvalue : Γ ⊢[PRAAx] bounded V C H)
    (hpay : Γ ⊢[PRAAx] le ((E*H+C*Q)*pw (two*F) K) ((Q*H)*B)) :
    Γ ⊢[PRAAx] le p (m+B) ⋏ le m (p+B) := by
  have d : Γ ⊢[PRAAx] le one (two*F) := positive_product two F (le_succ_self one) hF
  exact moment_directions_of_scaled_comparison p m _ V E Q C H (pw (two*F) K) B
    hQ hH (pw_one_le d K) (power_lower (quotient (qsub u qone) h) (two*F) K d hrate)
    hnear hvalue hpay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaMomentDirection
