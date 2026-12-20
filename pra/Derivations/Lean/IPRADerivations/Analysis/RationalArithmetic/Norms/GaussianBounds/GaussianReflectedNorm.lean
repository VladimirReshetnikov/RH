import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianWeightedNormDistance
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowers
import IPRADerivations.Analysis.Optimization.Convexity.Moduli.RationalConvexClockRescale
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.Names.Arithmetic.RationalGaussianNameEmbedding

/-! Compare weighted squared norms at weights `U/V` and `V/(P*U)`.
These weights multiply to `1/P`. The reflected sample multiplies its
input by a Gaussian factor and the second weight. The estimates track
the errors in the sample and the squared norm of the factor separately. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianReflectedNorm

open_ipra
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalDistanceOrder (distance_congr distance_radius_scale distance_radius_mono distance_triangle_scaled_left)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalNormSquareTransport (value product_value embed_value)
open GaussianRationalPowerAlgebra (swap_last qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianRationalRoundedPower (distance_mul_left_one multiply_distance_bound)
open GaussianRationalSyntheticDivision (qmul_congr qone)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open RationalArithmetic (add)
open RationalArgmin (rationalLE)
open RationalConvexClockRescale (fraction_rescale)
open RationalGaussianEmbedding (embed embed_multiply embed_congr)
open RationalNonnegativePowers (fraction_congr fraction_multiply)
open GaussianWeightedNormVariation (weightedNorm)
open GaussianWeightedNormDistance (weighted_as_product embedded_fraction_cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reflectedSample (G y P U V : PTm n) : PTm n :=
  qmul (embed (fraction V (P*U))) (qmul G y)

ipra_subst reflectedSample [RationalGaussianEmbedding.subst_embed, GaussianEuclideanDistanceName.subst_fraction,
  GaussianRationalHorner.subst_qmul]

private theorem weight_product (P U V : PTm n)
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

private theorem reciprocal_scale (P : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] qmul (embed (fraction one P)) (embed (fraction P one)) ≐ qone :=
  (qmul_congr (GaussianNaturalFraction.radius_embedding one P hP)
    (GaussianNaturalFraction.radius_embedding P one (le_refl one))).eqTrans
      (GaussianNaturalFraction.radius_reciprocal P one hP (le_refl one))

/-- Both weighted squared norms have the same factor. Their remaining
factors are the squared norm of `G` and the natural number `P`. -/
theorem reflected_norm_identity (G y P U V : PTm n)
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
      (qmul_congr (weight_product P U V hP hU hV) (.eqRefl b))
    exact (qmul_congr first (qmul_commutative g v)).eqTrans (qmul_associative (qmul c b) v g).eqSymm
  have first := (weighted_as_product (reflectedSample G y P U V) U V).eqTrans
    ((qmul_congr (.eqRefl a) square).eqTrans ((qmul_associative a (qmul b b) (qmul g v)).eqSymm.eqTrans gshift))
  have base : Γ ⊢[PRAAx] qmul (qmul c b) M ≐ b :=
    (swap_last c b M).eqTrans ((qmul_congr (reciprocal_scale P hP) (.eqRefl b)).eqTrans
      ((qmul_commutative qone b).eqTrans (qmul_one_right b (RationalGaussianEmbedding.embed_canonical _))))
  have second : Γ ⊢[PRAAx] qmul f M ≐ qmul b v :=
    (swap_last (qmul c b) v M).eqTrans (qmul_congr base (.eqRefl v))
  exact .andI first ((weighted_as_product y V (P*U)).eqTrans second.eqSymm)

/-- A bound `T` for the reflected weight controls the contribution
of the error in the squared norm of the multiplier. -/
theorem reflected_norm_distance {T : PTm n} (x y G P U V A B C e D g F : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] le one F) (time : Γ ⊢[PRAAx] le U V)
    (reciprocal : Γ ⊢[PRAAx] le V (T*(P*U)))
    (hx : Γ ⊢[PRAAx] bounded x A one) (hy : Γ ⊢[PRAAx] bounded y C one)
    (hr : Γ ⊢[PRAAx] bounded (reflectedSample G y P U V) B one)
    (inputNear : Γ ⊢[PRAAx] distanceBounded x (reflectedSample G y P U V) e D)
    (multiplierNear : Γ ⊢[PRAAx] distanceBounded (value G) (embed (fraction P one)) g F) :
    Γ ⊢[PRAAx] distanceBounded (embed (weightedNorm x U V)) (embed (weightedNorm y V (P*U)))
      (((A+B)*e)*F+(T*(C*C)*g)*D) (F*D) := by
  let Q := reflectedSample G y P U V
  let b := embed (fraction V (P*U))
  let c := embed (fraction one P)
  let v := value y
  let f := qmul (qmul c b) v
  have aCap := embedded_fraction_cap U V one hV (le_congr (.eqRefl _) (one_mul V).eqSymm time)
  have bCap := embedded_fraction_cap V (P*U) T (positive_product P U hP hU) reciprocal
  have cCap := embedded_fraction_cap one P one hP (le_congr (.eqRefl _) (one_mul P).eqSymm hP)
  have vCap := GaussianRationalNormSquareTransport.value_bound hy
  have fCap : Γ ⊢[PRAAx] bounded f (T*(C*C)) one :=
    bound_congr (.eqRefl _) (congrMul (one_mul _) (.eqRefl _)) (.eqRefl _)
      (bounded_product_one (bounded_product_one cCap bCap) vCap)
  have sampleNear := multiply_distance_bound _ _ _ _ _ hD aCap
    (GaussianRationalNormSquareTransport.distance x Q A B e D hD hx hr inputNear)
  have first := distance_congr (weighted_as_product x U V).eqSymm (weighted_as_product Q U V).eqSymm
    (.eqRefl _) (.eqRefl _) sampleNear
  ipra_rcases (reflected_norm_identity G y P U V hP hU hV) as ⟨readLow, readHigh⟩
  have second := distance_congr readLow.eqSymm readHigh.eqSymm (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hF fCap multiplierNear)
  exact distance_triangle_scaled_left hD hF first (distance_radius_scale hF hD second)

/-- A common error budget gives a one-sided order on weighted norms. -/
theorem reflected_norm_comparison {T : PTm n} (x y G P U V A B C e D g F E H : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] le one F) (hH : Γ ⊢[PRAAx] le one H)
    (time : Γ ⊢[PRAAx] le U V) (reciprocal : Γ ⊢[PRAAx] le V (T*(P*U)))
    (hx : Γ ⊢[PRAAx] bounded x A one) (hy : Γ ⊢[PRAAx] bounded y C one)
    (hr : Γ ⊢[PRAAx] bounded (reflectedSample G y P U V) B one)
    (inputNear : Γ ⊢[PRAAx] distanceBounded x (reflectedSample G y P U V) e D)
    (multiplierNear : Γ ⊢[PRAAx] distanceBounded (value G) (embed (fraction P one)) g F)
    (paid : Γ ⊢[PRAAx] le ((((A+B)*e)*F+(T*(C*C)*g)*D)*H) (E*(F*D))) :
    Γ ⊢[PRAAx] rationalLE (weightedNorm x U V) (add (weightedNorm y V (P*U)) (fraction E H)) := by
  have near := reflected_norm_distance x y G P U V A B C e D g F hP hU hV hD hF
    time reciprocal hx hy hr inputNear multiplierNear
  have paidNear := distance_radius_mono _ _ _ _ _ _ (positive_product F D hF hD) hH paid near
  have delta := (RationalGaussianNameEmbedding.distance_iff_radius _ _ _ _ hH).iffMp paidNear
  exact RationalConvexEndpointBudget.order_of_upper _ _ _ _ hH
    (RationalValueBounds.upper_of_radius _ _ _ _ delta)

#print axioms reflected_norm_identity
#print axioms reflected_norm_distance
#print axioms reflected_norm_comparison

end LeanProofs.IPRA.Analysis.GaussianReflectedNorm
