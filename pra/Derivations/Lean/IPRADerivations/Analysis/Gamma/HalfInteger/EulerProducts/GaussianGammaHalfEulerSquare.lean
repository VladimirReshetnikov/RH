import IPRADerivations.Analysis.Gamma.HalfInteger.EulerProducts.GaussianGammaHalfEulerHead
import IPRADerivations.Analysis.Gamma.HalfInteger.EulerProducts.GaussianGammaHalfEulerExponential
import IPRADerivations.Analysis.Stirling.Wallis.GaussianGammaHalfWallisRate

/-!
# Exact square of the original finite Gamma at one half

The original pole-free reciprocal name of the finite Euler approximant has
the square (4N(2N)!!^2/(2N+1)!!^2). The existing named inverse law and the
exact head and exponential values derive this identity. In particular the
finite expression agrees with the same double-factorial Wallis expression
that is compared with the arctangent quadrature.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianGammaHalfEulerSquare

open_ipra
open GaussianGammaHalfEulerHead (numerator denominator value original_run denominator_positive)
open GaussianGammaHalfWallisRate (squareNum squareDen wallisValue square_denominator square_denominator_positive)
open GaussianGammaFiniteApproximantName (qF qData q_regular)
open GaussianGammaEulerReciprocalInverse (eulerF eulerData euler_regular euler_product)
open GaussianGammaReciprocalInverse (named_product_exchange inverse_pairs constant_inverse)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianGammaWeierstrassApproximant (constant_product_cross constant_data_cross)
open GaussianGammaAdjacentCutoff (multiply_cross)
open GaussianNameRingLaws (oneF one_fast multiply_associative multiply_one multiply_one_left)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_trans)
open GaussianEuclideanDistanceName (pointCN)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalSyntheticDivision (qone)
open GaussianEulerDampedTimeRate (fraction_product)
open GaussianCompactRiemannName (fraction_congr)
open ComplexLogarithmRemainder (oneCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def squareF (f : PR 2) : PR 2 := multiplyF f f
def squareData (f : PR 2) (x : PTm n) : PTm n := multiplyData f f x x
def qHalf (N : PTm n) : PTm n := qData oneCode two N
def eulerHalf (N : PTm n) : PTm n := eulerData oneCode one two two N
def reciprocalSquare (N : PTm n) : PTm n := fraction (squareDen N) (squareNum N)

ipra_subst squareData

theorem euler_source (N : PTm n) (hN : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] GaussianGammaEulerReciprocalInverse.source oneCode one two one two N :=
  .andI (GaussianGammaDensityDomain.base_gamma_source oneCode one two two GaussianGammaHalfIntegerDomain.half_source)
    (le_congr (Common.mul_one_right two).eqSymm (.eqRefl _) hN)

theorem square_positive (N : PTm n) (hN : Γ ⊢[PRAAx] le one N) : Γ ⊢[PRAAx] le one (squareNum N) :=
  have he : Γ ⊢[PRAAx] le one (WallisFinite.db N) :=
    le_congr (.eqRefl _) (LeanProofs.IPRA.Probability.NormalMoments.edf_eq N).eqSymm
      (positive_product _ _ (GaussianCoefficientNameBounds.unit_positive N) (GaussianGammaHalfRisingFactorial.factorial_positive N))
  positive_product _ _ (positive_product _ _ (zero_lt_succ _) hN) (positive_product _ _ he he)

theorem inverse_fraction (a b : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] qmul (fraction a b) (fraction b a) ≐ qone :=
  (fraction_product a b b a hb ha).eqTrans
    ((fraction_congr _ _ _ _ (by ipra_ring) (by ipra_ring)).eqTrans
      ((GaussianCompactRiemannSplit.fraction_cancel (a*b) one one (positive_product _ _ ha hb) (le_refl one)).eqTrans
        GaussianGammaFactorialValues.natural_one))

theorem reciprocal_fraction (N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] GaussianGammaEulerShiftLimit.reciprocalPoint N ≐ fraction one N := by
  apply GaussianGammaFiniteValueProperness.fraction_equal _ _ N hN
  apply GaussianRootAlgebra.equal_of_values <;>
    simp only [GaussianRootAlgebra.re_scale,GaussianRootAlgebra.im_scale,
      GaussianRootAlgebra.re_one,GaussianRootAlgebra.im_one] <;> (ipra_simps; ring)

theorem q_square_value (N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] crossEquivalent (squareF qF) constantF (squareData qF (qHalf N)) (reciprocalSquare N) := by
  let E := GaussianGammaHalfEulerExponential.expF
  let e := GaussianGammaHalfEulerExponential.halfData N
  let X := GaussianGammaEulerHead.run oneCode two N
  let H := numerator N
  let D := denominator N
  let C := qmul (value N) (value N)
  let t := GaussianGammaEulerShiftLimit.reciprocalPoint N
  have hx : Γ ⊢[PRAAx] pointCN constantF X := constant_regular _
  have he : Γ ⊢[PRAAx] pointCN E e := GaussianGammaHalfEulerExponential.half_regular N hN
  have hD : Γ ⊢[PRAAx] le one D := denominator_positive N
  have eq : Γ ⊢[PRAAx] qmul C t ≐ reciprocalSquare N :=
    (GaussianRationalSyntheticDivision.qmul_congr (fraction_product H D H D hD hD) (reciprocal_fraction N hN)).eqTrans
      ((fraction_product (H*H) (D*D) one N (positive_product _ _ hD hD) hN).eqTrans
        (fraction_congr _ _ _ _ ((by ipra_ring : Γ ⊢[PRAAx] H*H*one ≐ H*H).eqTrans (square_denominator N).eqSymm)
          (by unfold D denominator squareNum GaussianGammaHalfWallisRate.evenSquare; ipra_ring)))
  exact cross_trans _ _ _ _ _ _ (named_product_exchange constantF E constantF E X e X e hx he hx he)
    (cross_trans _ _ _ _ _ _ (multiply_cross (squareF constantF) constantF (squareF E) constantF
        (squareData constantF X) C (squareData E e) t
        (multiply_fast _ _ _ _ hx hx) (constant_regular _) (multiply_fast _ _ _ _ he he) (constant_regular _)
        (cross_trans _ _ _ _ _ _ (constant_product_cross X X)
          (constant_data_cross _ _ (GaussianRationalSyntheticDivision.qmul_congr (original_run N) (original_run N))))
        (GaussianGammaHalfEulerExponential.square_value N hN))
      (cross_trans _ _ _ _ _ _ (constant_product_cross C t) (constant_data_cross _ _ eq)))

theorem cancel_inverse_constant (F : PR 2) (x a b : PTm n)
    (hx : Γ ⊢[PRAAx] pointCN F x) (hab : Γ ⊢[PRAAx] qmul a b ≐ qone)
    (h : Γ ⊢[PRAAx] crossEquivalent (multiplyF constantF F) oneF
      (multiplyData constantF F b x) a) :
    Γ ⊢[PRAAx] crossEquivalent F constantF x a := by
  have ha : Γ ⊢[PRAAx] pointCN constantF a := constant_regular _
  have hb : Γ ⊢[PRAAx] pointCN constantF b := constant_regular _
  exact cross_trans _ _ _ _ _ _
    (cross_symm _ _ _ _ (cross_trans _ _ _ _ _ _
      (multiply_cross (multiplyF constantF constantF) oneF F F (multiplyData constantF constantF a b) x x x
        (multiply_fast _ _ _ _ ha hb) (one_fast x) hx hx (constant_inverse a b x hab) (cross_refl F x hx))
      (multiply_one_left F x hx)))
    (cross_trans _ _ _ _ _ _ (multiply_associative constantF constantF F a b x ha hb hx)
      (cross_trans _ _ _ _ _ _ (multiply_cross constantF constantF (multiplyF constantF F) oneF a a
          (multiplyData constantF F b x) a ha ha (multiply_fast _ _ _ _ hb hx) (one_fast a) (cross_refl constantF a ha) h)
        (multiply_one constantF a ha)))

theorem euler_square_value (N : PTm n) (hN : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] crossEquivalent (squareF eulerF) constantF (squareData eulerF (eulerHalf N)) (wallisValue N) := by
  let X := qHalf N
  let Y := eulerHalf N
  have src := euler_source N hN
  have hp : Γ ⊢[PRAAx] le one N := le_trans (zero_lt_succ one) hN
  have hq : Γ ⊢[PRAAx] pointCN qF X := q_regular oneCode two N hp
  have he : Γ ⊢[PRAAx] pointCN eulerF Y := euler_regular oneCode one two one two N src
  have p : Γ ⊢[PRAAx] crossEquivalent (multiplyF qF eulerF) oneF (multiplyData qF eulerF X Y) (wallisValue N) :=
    cross_trans _ _ _ _ _ _ (euler_product oneCode one two one two N src)
      (GaussianBoundedInverseApartness.ones_equivalent X (wallisValue N))
  have hsq : Γ ⊢[PRAAx] pointCN (squareF eulerF) (squareData eulerF Y) := multiply_fast _ _ _ _ he he
  exact cancel_inverse_constant _ _ (wallisValue N) (reciprocalSquare N) hsq
    (inverse_fraction _ _ (square_positive N hp) (square_denominator_positive N))
    (cross_trans _ _ _ _ _ _
      (multiply_cross constantF (squareF qF) (squareF eulerF) (squareF eulerF)
        (reciprocalSquare N) (squareData qF X) (squareData eulerF Y) (squareData eulerF Y)
        (constant_regular _) (multiply_fast _ _ _ _ hq hq) hsq hsq (cross_symm _ _ _ _ (q_square_value N hp)) (cross_refl _ _ hsq))
      (inverse_pairs qF qF eulerF eulerF X X Y Y (wallisValue N) hq hq he he p p))

theorem actual_half_Q_square_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
    (le one (var 0) ⟶ crossEquivalent (squareF qF) constantF (squareData qF (qHalf (var 0))) (reciprocalSquare (var 0))) :=
  closeUniv 1 (.impI (q_square_value _ Prf.hyp0))

theorem actual_half_Euler_Gamma_square_Wallis_value_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
    (le two (var 0) ⟶ crossEquivalent (squareF eulerF) constantF (squareData eulerF (eulerHalf (var 0))) (wallisValue (var 0))) :=
  closeUniv 1 (.impI (euler_square_value _ Prf.hyp0))

end LeanProofs.IPRA.Analysis.GaussianGammaHalfEulerSquare
