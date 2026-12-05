import IPRADerivations.Analysis.Gamma.Ratios.Wendel.GaussianGammaRationalWendelBoundary
import IPRADerivations.Analysis.Gamma.Convexity.GaussianGammaStrongLogConvexityAlgebra
import IPRADerivations.Analysis.Names.Scaling.GaussianNamedNaturalScaleOrder

/-!
# Strictly positive rational scaling and sign reversal of real name order

An exact natural denominator cancels the fractional coefficient.
Negation reverses order by adding the two opposite names and cancelling
each common sum.
-/

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.Analysis.GaussianNamedRealOrderLinear

open_ipra
open GaussianEuclideanDistanceName (pointCN)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianGammaEulerRationalLogOrder (add_order order_refl)
open GaussianGammaStrongLogConvexityAlgebra (add_negative_front)
open GaussianNameArithmetic (addF addData add_fast multiplyF multiplyData multiply_fast recode_congr)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_trans)
open GaussianNameRingLaws (negativeF negativeData negative_fast negative_at add_associative)
open GaussianNamedPositiveExponentialOrder (realOrder)
open GaussianNaturalScaleProductName (productF productData)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalHorner (qzero qmul)
open GaussianRationalMetric (qsub qsub_canonical)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qsub_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "C" => constantF

theorem negative_constant_at (c p : PTm n) : Γ ⊢[PRAAx]
    ap2 (negativeF C) p (negativeData c) ≐ qsub qzero c :=
  (negative_at C c p).eqTrans
    ((recode_congr (qsub_congr (.eqRefl _) (constant_at _ c))).eqTrans
      (GaussianExponentialReference.recode_fixed _ (qsub_canonical _ _)))

theorem negative_constant (c : PTm n) : Γ ⊢[PRAAx]
    crossEquivalent (negativeF C) C (negativeData c) (qsub qzero c) := by
  apply GaussianNameConjugation.equal_samples_cross _ _ _ _
    (negative_fast _ _ (constant_regular _)) (constant_regular _)
  refine .allI ?_
  simpa [Syn.shift] using (negative_constant_at (Γ := Γ.map Fm.shift) (Syn.shift c) (var 0)).eqTrans
    (constant_at (var 0) (qsub qzero (Syn.shift c))).eqSymm

theorem negative_order (F J : PR 2) (x y : PTm n) (hf : Γ ⊢[PRAAx] pointCN F x)
    (hj : Γ ⊢[PRAAx] pointCN J y) (h : Γ ⊢[PRAAx] realOrder F J x y) :
    Γ ⊢[PRAAx] realOrder (negativeF J) (negativeF F) (negativeData y) (negativeData x) := by
  let A := negativeF J
  let B := negativeF F
  let a := negativeData y
  let b := negativeData x
  have ha := negative_fast J y hj
  have hb := negative_fast F x hf
  have l := add_order A A F J a a x y (order_refl _ _ ha) h
  have both := add_order (addF A F) (addF A J) B B (addData a x) (addData a y) b b l (order_refl _ _ hb)
  have left := GaussianNamedStrictOrderDifference.sum_sub_right A F a x ha hf
  have right := cross_trans _ _ _ _ _ _ (add_associative A J B a y b ha hj hb)
    (add_negative_front J B y b hj hb)
  exact GaussianNamedRealOrderTransport.transport _ _ _ _ _ _ _ _ (cross_symm _ _ _ _ left) right both

private theorem minus_product_raw (f : PR 2) (p x : PTm n) : Γ ⊢[PRAAx]
    ap2 (GaussianNameArithmetic.multiplyRawF C f) p
      (GaussianNameArithmetic.data GaussianRationalMatrixFiniteSums.minusOne x) ≐
      ap2 (GaussianNameRingLaws.negativeRawF f) p x := by
  let q := ap2 f p x
  have read := GaussianNameArithmetic.multiply_raw_at (Γ := Γ) C f p
    (GaussianRationalMatrixFiniteSums.minusOne : PTm n) x
  exact read.eqTrans ((GaussianRationalSyntheticDivision.qmul_congr (constant_at p _) (.eqRefl q)).eqTrans
    ((GaussianRationalMatrixFiniteSums.negative_as_minusOne q).eqSymm.eqTrans
      ((GaussianRationalSyntheticDivision.qzero_add _ (GaussianRationalMetric.qnegative_canonical q)).eqSymm.eqTrans
        (GaussianNameRingLaws.negative_raw_at f x p).eqSymm)))

theorem minus_product_cross (f : PR 2) (x : PTm n) (hf : Γ ⊢[PRAAx] pointCN f x) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF C f) (negativeF f)
      (multiplyData C f GaussianRationalMatrixFiniteSums.minusOne x) (negativeData x) := by
  refine GaussianValueNormalizerExtensionality.normalized_names_equivalent
    (GaussianNameArithmetic.multiplyRawF C f) (GaussianNameRingLaws.negativeRawF f)
    (GaussianNameArithmetic.multiplyModulus C f GaussianRationalMatrixFiniteSums.minusOne x) (one+one)
    (GaussianNameArithmetic.data GaussianRationalMatrixFiniteSums.minusOne x) x zero
    (GaussianNameArithmetic.multiply_regular _ _ _ _ (constant_regular _) hf)
    (GaussianNameRingLaws.negative_regular f x hf) (.allI ?_)
  let y := Syn.shift x
  let p : PTm (n+1) := var 0
  have e := minus_product_raw (Γ := Γ.map Fm.shift) f p y
  have bd := GaussianRationalPowerDifference.distance_refl_zero (Γ := Γ.map Fm.shift)
    (ap2 (GaussianNameRingLaws.negativeRawF f) p y)
    (GaussianCoefficientNameBounds.unit p) (GaussianCoefficientNameBounds.unit_positive p)
  simpa only [Syn.shift, GaussianNameArithmetic.subst_data,
    GaussianRationalMatrixFiniteSums.subst_minusOne, ConciseIPRA.PTm.subst_zero, y, p] using
    GaussianRationalDistanceOrder.distance_congr e.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) bd

theorem reflect_negative_order (f g : PR 2) (x y : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y)
    (h : Γ ⊢[PRAAx] realOrder (negativeF g) (negativeF f) (negativeData y) (negativeData x)) :
    Γ ⊢[PRAAx] realOrder f g x y := by
  let a := addData y x
  let b := addData x y
  let A := addF g f
  let B := addF f g
  let F := negativeF f
  let u := negativeData x
  have ha := add_fast g f y x hg hf
  have hb := add_fast f g x y hf hg
  have hu := negative_fast f x hf
  have expansion := add_order (negativeF g) F A A (negativeData y) u a a h (order_refl _ _ ha)
  have left := add_negative_front g f y x hg hf
  have right := GaussianNamedGammaHalfShift.add_cross F F A B u u a b hu hu ha hb (cross_refl _ _ hu)
    (GaussianNameRingLaws.add_commutative g f y x hg hf)
  exact GaussianNamedRealOrderTransport.transport _ _ _ _ _ _ _ _ (cross_symm _ _ _ _ left)
    (cross_trans _ _ _ _ _ _ right (add_negative_front f g x y hf hg)) expansion

theorem negative_strict_order (f g : PR 2) (x y : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y)
    (h : Γ ⊢[PRAAx] GaussianStirlingMultiplicativeBoundsStrictOrder.strictOrder f g x y) :
    Γ ⊢[PRAAx] GaussianStirlingMultiplicativeBoundsStrictOrder.strictOrder
      (negativeF g) (negativeF f) (negativeData y) (negativeData x) :=
  .andI (negative_order f g x y hf hg h.andE₁)
    (.impI (h.andE₂.wk.impE (reflect_negative_order g f y x hg.wk hf.wk Prf.hyp0)))

theorem reflect_negative_strict (f g : PR 2) (x y : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y)
    (h : Γ ⊢[PRAAx] GaussianStirlingMultiplicativeBoundsStrictOrder.strictOrder
      (negativeF g) (negativeF f) (negativeData y) (negativeData x)) :
    Γ ⊢[PRAAx] GaussianStirlingMultiplicativeBoundsStrictOrder.strictOrder f g x y :=
  .andI (reflect_negative_order f g x y hf hg h.andE₁)
    (.impI (h.andE₂.wk.impE (negative_order g f y x hg.wk hf.wk Prf.hyp0)))

def fractionData (f : PR 2) (r b x : PTm n) : PTm n := multiplyData C f (fraction r b) x

theorem fractional_regular (f : PR 2) (r b x : PTm n) (h : Γ ⊢[PRAAx] pointCN f x) :
    Γ ⊢[PRAAx] pointCN (productF f) (fractionData f r b x) := multiply_fast _ _ _ _ (constant_regular _) h

theorem scaled_fraction (f : PR 2) (r b x : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] pointCN f x) :
    Γ ⊢[PRAAx] crossEquivalent (productF (productF f)) (productF f) (productData (productF f) b (fractionData f r b x))
      (productData f r x) := by
  let B := naturalPoint b
  let R := fraction r b
  let U := naturalPoint r
  have hB := constant_regular (Γ := Γ) B
  have hR := constant_regular (Γ := Γ) R
  have hU := constant_regular (Γ := Γ) U
  have step := GaussianNameRingLaws.multiply_associative C C f B R x hB hR h
  have point := cross_trans _ _ _ _ _ _ (GaussianGammaWeierstrassApproximant.constant_product_cross B R)
    (GaussianGammaWeierstrassApproximant.constant_data_cross _ _ (GaussianGammaRationalUnscaledChord.fraction_cancels r b hb))
  have fold := GaussianGammaAdjacentCutoff.multiply_cross (multiplyF C C) C f f
    (multiplyData C C B R) U x x (multiply_fast _ _ _ _ hB hR) hU h h point (cross_refl _ _ h)
  exact cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ step) fold

theorem fractional_order (f g : PR 2) (r b x y : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y) (h : Γ ⊢[PRAAx] realOrder f g x y) :
    Γ ⊢[PRAAx] realOrder (productF f) (productF g) (fractionData f r b x) (fractionData g r b y) := by
  apply GaussianNamedNaturalScaleOrder.reflect_order _ _ b _ _ hb
    (fractional_regular f r b x hf) (fractional_regular g r b y hg)
  exact GaussianNamedRealOrderTransport.transport _ _ _ _ _ _ _ _ (scaled_fraction f r b x hb hf)
    (cross_symm _ _ _ _ (scaled_fraction g r b y hb hg))
    (GaussianNamedNaturalScaleOrder.preserve_order f g r x y hf hg h)

end LeanProofs.IPRA.Analysis.GaussianNamedRealOrderLinear
