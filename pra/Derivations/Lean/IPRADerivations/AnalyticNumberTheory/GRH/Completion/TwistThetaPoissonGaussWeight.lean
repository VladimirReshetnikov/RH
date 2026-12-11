import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaWeightedNormDistance
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowers
import IPRADerivations.Analysis.Optimization.Convexity.Moduli.RationalConvexClockRescale
import IPRADerivations.Core.LogicTactics

/-! The Gauss-sum normalization converts a complex reciprocal theta
comparison into the actual weighted squared-norm comparison. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPoissonGaussWeight

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction)
open GaussianEulerDecayOrder (fraction_embedding)
open GaussianEulerExponentCompactBounds (fraction_bound)
open GaussianRationalConjugation (point_bound)
open GaussianRationalDistanceOrder (distance_congr distance_radius_scale distance_radius_mono distance_triangle_scaled_left)
open GaussianRationalHorner (qmul qmul_canonical positive_product)
open GaussianRationalMetric (bounded distanceBounded qnormSq)
open GaussianRationalNormSquareTransport (value actual_squared_norm product_value embed_value)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianRationalRoundedPower (distance_mul_left_one multiply_distance_bound)
open GaussianRationalSyntheticDivision (qmul_congr qone)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open RationalArithmetic (add multiply)
open RationalArgmin (rationalLE)
open RationalConvexClockRescale (fraction_rescale)
open RationalGaussianEmbedding (embed embed_multiply embed_one embed_congr)
open RationalNonnegativePowers (fraction_congr fraction_multiply)
open TwistThetaWeightedNormVariation (weightedNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reflectedSample (G y P U V : PTm n) : PTm n :=
  qmul (embed (fraction V (P*U))) (qmul G y)

ipra_subst reflectedSample [RationalGaussianEmbedding.subst_embed, GaussianEuclideanDistanceName.subst_fraction,
  GaussianRationalHorner.subst_qmul]

private theorem weighted_as_product (z U V : PTm n) :
    Γ ⊢[PRAAx] embed (weightedNorm z U V) ≐ qmul (embed (fraction U V)) (value z) :=
  (embed_multiply (fraction U V) (qnormSq z)).eqTrans
    (qmul_congr (.eqRefl _) (actual_squared_norm z).eqSymm)

private theorem embedded_fraction_cap (A B C : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (cap : Γ ⊢[PRAAx] le A (C*B)) : Γ ⊢[PRAAx] bounded (embed (fraction A B)) C one :=
  bound_congr (fraction_embedding A B hB).eqSymm (.eqRefl _) (.eqRefl _) (fraction_bound A B C hB cap)

private theorem reciprocal_pair (P U V : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] qmul (embed (fraction U V)) (embed (fraction V (P*U))) ≐ embed (fraction one P) := by
  let E := U*V
  have hE := positive_product U V hU hV
  have hPU := positive_product P U hP hU
  have read : Γ ⊢[PRAAx] fraction (U*V) (V*(P*U)) ≐ fraction (one*E) (P*E) :=
    fraction_congr (one_mul E).eqSymm (by unfold E; ipra_ring)
  have scalar := (fraction_multiply U V V (P*U) hV hPU).eqTrans
    (read.eqTrans (fraction_rescale one P E hP hE))
  exact (embed_multiply _ _).eqSymm.eqTrans (embed_congr scalar)

private theorem reciprocal_conductor (P : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] qmul (embed (fraction one P)) (embed (fraction P one)) ≐ qone := by
  have read : Γ ⊢[PRAAx] fraction (one*P) (P*one) ≐ fraction (one*P) (one*P) :=
    fraction_congr (.eqRefl _) (mul_comm P one)
  have scalar := (fraction_multiply one P P one hP (le_refl one)).eqTrans
    (read.eqTrans (fraction_rescale one one P (le_refl one) hP))
  exact (embed_multiply _ _).eqSymm.eqTrans ((embed_congr scalar).eqTrans embed_one)

private theorem shuffle_tail (a b c : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul a b) c ≐ qmul (qmul a c) b :=
  (qmul_associative a b c).eqTrans ((qmul_congr (.eqRefl a) (qmul_commutative b c)).eqTrans
    (qmul_associative a c b).eqSymm)

/-- The native squared norm of the reflected candidate and the actual
high weighted norm have one common multiplier. Replacing only the
Gauss energy by the conductor gives exactly the latter. -/
theorem weighted_gauss_readback (G y P U V : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V) :
    let b := embed (fraction V (P*U))
    let c := embed (fraction one P)
    let f := qmul (qmul c b) (value y)
    Γ ⊢[PRAAx] (embed (weightedNorm (reflectedSample G y P U V) U V) ≐ qmul f (value G)) ⋏
      (embed (weightedNorm y V (P*U)) ≐ qmul f (embed (fraction P one))) := by
  intro b c f
  let a := embed (fraction U V)
  let g := value G
  let v := value y
  let M := embed (fraction P one)
  have square : Γ ⊢[PRAAx] value (reflectedSample G y P U V) ≐ qmul (qmul b b) (qmul g v) :=
    (product_value b (qmul G y)).eqTrans (qmul_congr (embed_value _) (product_value G y))
  have gshift : Γ ⊢[PRAAx] qmul (qmul a (qmul b b)) (qmul g v) ≐ qmul f g := by
    have first := (qmul_associative a b b).eqSymm.eqTrans
      (qmul_congr (reciprocal_pair P U V hP hU hV) (.eqRefl b))
    exact (qmul_congr first (qmul_commutative g v)).eqTrans (qmul_associative (qmul c b) v g).eqSymm
  have first := (weighted_as_product (reflectedSample G y P U V) U V).eqTrans
    ((qmul_congr (.eqRefl a) square).eqTrans ((qmul_associative a (qmul b b) (qmul g v)).eqSymm.eqTrans gshift))
  have base : Γ ⊢[PRAAx] qmul (qmul c b) M ≐ b :=
    (shuffle_tail c b M).eqTrans ((qmul_congr (reciprocal_conductor P hP) (.eqRefl b)).eqTrans
      ((qmul_commutative qone b).eqTrans (qmul_one_right b (RationalGaussianEmbedding.embed_canonical _))))
  have second : Γ ⊢[PRAAx] qmul f M ≐ qmul b v :=
    (shuffle_tail (qmul c b) v M).eqTrans (qmul_congr base (.eqRefl v))
  exact .andI first ((weighted_as_product y V (P*U)).eqTrans second.eqSymm)

/-- A finite complex Poisson comparison and a finite Gauss energy
comparison give a distance between the two literal weighted norms.
Their precision denominators are independent. -/
theorem weighted_distance_of_gauss (x y G P U V A B C e D g F : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] le one F) (time : Γ ⊢[PRAAx] le U V)
    (reciprocal : Γ ⊢[PRAAx] le V (num 16*(P*U)))
    (hx : Γ ⊢[PRAAx] bounded x A one) (hy : Γ ⊢[PRAAx] bounded y C one)
    (hr : Γ ⊢[PRAAx] bounded (reflectedSample G y P U V) B one)
    (theta : Γ ⊢[PRAAx] distanceBounded x (reflectedSample G y P U V) e D)
    (gauss : Γ ⊢[PRAAx] distanceBounded (value G) (embed (fraction P one)) g F) :
    Γ ⊢[PRAAx] distanceBounded (embed (weightedNorm x U V)) (embed (weightedNorm y V (P*U)))
      (((A+B)*e)*F+(num 16*(C*C)*g)*D) (F*D) := by
  let Q := reflectedSample G y P U V
  let b := embed (fraction V (P*U))
  let c := embed (fraction one P)
  let v := value y
  let f := qmul (qmul c b) v
  have aCap := embedded_fraction_cap U V one hV (le_congr (.eqRefl _) (one_mul V).eqSymm time)
  have bCap := embedded_fraction_cap V (P*U) (num 16) (positive_product P U hP hU) reciprocal
  have cCap := embedded_fraction_cap one P one hP (le_congr (.eqRefl _) (one_mul P).eqSymm hP)
  have vCap : Γ ⊢[PRAAx] bounded v (C*C) one :=
    bounded_product_one hy (point_bound y C one (le_refl one) hy)
  have fCap : Γ ⊢[PRAAx] bounded f (num 16*(C*C)) one :=
    bound_congr (.eqRefl _) (congrMul (one_mul _) (.eqRefl _)) (.eqRefl _)
      (bounded_product_one (bounded_product_one cCap bCap) vCap)
  have thetaNear := multiply_distance_bound _ _ _ _ _ hD aCap
    (GaussianRationalNormSquareTransport.distance x Q A B e D hD hx hr theta)
  have first := distance_congr (weighted_as_product x U V).eqSymm (weighted_as_product Q U V).eqSymm
    (.eqRefl _) (.eqRefl _) thetaNear
  ipra_rcases (weighted_gauss_readback G y P U V hP hU hV) as ⟨readLow, readHigh⟩
  have second := distance_congr readLow.eqSymm readHigh.eqSymm (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hF fCap gauss)
  exact distance_triangle_scaled_left hD hF first (distance_radius_scale hF hD second)

private theorem weighted_real_coordinate (z U V : PTm n) :
    Γ ⊢[PRAAx] fstT (embed (weightedNorm z U V)) ≐ weightedNorm z U V :=
  (fst_pair _ _).eqTrans (RationalNormalForm.normalize_fixed_point _
    (RationalArithmetic.multiply_guard (fraction U V) (qnormSq z)))

/-- As soon as the two literal errors meet the supplied budget, the
exact one-sided weighted order is available to the reciprocal fold. -/
theorem weighted_comparison_of_gauss (x y G P U V A B C e D g F E H : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] le one F) (hH : Γ ⊢[PRAAx] le one H)
    (time : Γ ⊢[PRAAx] le U V) (reciprocal : Γ ⊢[PRAAx] le V (num 16*(P*U)))
    (hx : Γ ⊢[PRAAx] bounded x A one) (hy : Γ ⊢[PRAAx] bounded y C one)
    (hr : Γ ⊢[PRAAx] bounded (reflectedSample G y P U V) B one)
    (theta : Γ ⊢[PRAAx] distanceBounded x (reflectedSample G y P U V) e D)
    (gauss : Γ ⊢[PRAAx] distanceBounded (value G) (embed (fraction P one)) g F)
    (paid : Γ ⊢[PRAAx] le ((((A+B)*e)*F+(num 16*(C*C)*g)*D)*H) (E*(F*D))) :
    Γ ⊢[PRAAx] rationalLE (weightedNorm x U V) (add (weightedNorm y V (P*U)) (fraction E H)) := by
  have near := weighted_distance_of_gauss x y G P U V A B C e D g F hP hU hV hD hF time reciprocal hx hy hr theta gauss
  have paidNear := distance_radius_mono _ _ _ _ _ _ (positive_product F D hF hD) hH paid near
  have delta := GaussianNamedPositiveExponentialOrder.scalar_coordinate_distance _ _ _ _ hH paidNear
  have bound := RationalValueBounds.upper_of_radius _ _ _ _ delta
  exact RationalConvexEndpointBudget.order_of_upper _ _ _ _ hH
    (RationalValueBounds.upper_congr (weighted_real_coordinate x U V) (weighted_real_coordinate y V (P*U))
      (.eqRefl _) (.eqRefl _) bound)

#print axioms weighted_gauss_readback
#print axioms weighted_distance_of_gauss
#print axioms weighted_comparison_of_gauss

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPoissonGaussWeight
