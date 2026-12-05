import IPRADerivations.Analysis.Stirling.AllOrders.ImproperBounds.SignedRemainder.GaussianStirlingAllOrderSignedParityAlgebra
import IPRADerivations.Analysis.Names.Order.GaussianNamedRealOrderLinear

/-!
# Strict bounds on the un-oriented log-Stirling error

At even truncation orders the original error lies strictly between
zero and the first omitted term. At odd orders it lies strictly
between the first omitted term and zero. The comparison uses the
actual literal truncation and its original error name.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianStirlingAllOrderSignedParity

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianGammaCanonicalExponent (constantF constant_regular constant_at)
open GaussianGammaAdjacentCutoff (multiply_cross)
open GaussianGammaEulerRationalLogOrder (add_order order_refl)
open GaussianGammaStrongLogConvexityAlgebra (add_negative_front)
open GaussianNameArithmetic (multiplyF multiplyData multiplyRawF multiplyModulus multiply_fast multiply_raw_at multiply_regular
  addF addData add_fast)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_trans)
open GaussianNameRingLaws (negativeF negativeData negative_fast negativeRawF negative_raw_at
  negative_regular oneF one_fast multiply_one_left add_commutative)
open GaussianNamedGammaHalfShift (add_cross)
open GaussianNamedPositiveExponentialOrder (realOrder)
open GaussianNamedRealOrderLinear (negative_order negative_constant)
open GaussianNamedRealOrderTransport (transport)
open GaussianRationalHorner (qzero qmul)
open GaussianRationalMatrixFiniteSums (minusOne negative_as_minusOne)
open GaussianRationalMetric (qnegative qsub qnegative_canonical)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qzero_add)
open GaussianRationalReciprocal (qone)
open GaussianSignedNameExponentialOrder (constant_equal_cross)
open GaussianStirlingNames (source)
open GaussianStirlingAllOrderLogTruncation (errorF errorData error_regular)
open GaussianStirlingAllOrderSignedBounds (original_strict_oriented_bracket)
open GaussianStirlingAllOrderSignedBoundsTransport (orientedCap)
open GaussianStirlingAllOrderSignedLower (orientedF orientedData zeroPoint)
open GaussianStirlingAllOrderSignedLowerAlgebra (orientationPoint)
open GaussianStirlingAllOrderSignedParityAlgebra (orientation_even orientation_odd even_cap odd_cap)
open GaussianStirlingAllOrderTruncationAlgebra (correction)
open GaussianStirlingMultiplicativeBoundsStrictOrder (strictOrder strict_transport)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "C" => constantF

theorem oriented_even (m : ℕ) (hm : Even m) (A B x : PTm n) (hs : Γ ⊢[PRAAx] source A B) :
    Γ ⊢[PRAAx] crossEquivalent orientedF errorF (orientedData m A B x) (errorData m A B x) := by
  let y := errorData m A B x
  let S := orientationPoint (n := n) m
  have hy := error_regular m A B x hs
  have h := cross_trans C C oneF S qone y (constant_equal_cross (Γ := Γ) S _ (orientation_even m hm))
    (GaussianArctangentExponentialPeriod.constant_one_cross y)
  exact GaussianNameRingLaws.multiply_unit_left C errorF S y y (constant_regular S) hy h

theorem even_bracket (m : ℕ) (hm : Even m) (A B x : PTm n) (hs : Γ ⊢[PRAAx] source A B) :
    Γ ⊢[PRAAx] strictOrder C errorF zeroPoint (errorData m A B x) ⋏
      strictOrder errorF C (errorData m A B x) (correction m A B) := by
  have b := original_strict_oriented_bracket m A B x hs
  have mid := oriented_even m hm A B x hs
  have c := constant_equal_cross (Γ := Γ) _ _ (even_cap m hm A B)
  exact .andI (strict_transport _ _ _ _ _ _ _ _ (cross_refl _ _ (constant_regular _)) mid b.andE₁)
    (strict_transport _ _ _ _ _ _ _ _ (cross_symm _ _ _ _ mid) c b.andE₂)

theorem oriented_odd (m : ℕ) (hm : Odd m) (A B x : PTm n) (hs : Γ ⊢[PRAAx] source A B) :
    Γ ⊢[PRAAx] crossEquivalent orientedF (negativeF errorF) (orientedData m A B x)
      (negativeData (errorData m A B x)) := by
  let y := errorData m A B x
  let S := orientationPoint (n := n) m
  have hy := error_regular m A B x hs
  have mid := multiply_cross C C errorF errorF S minusOne y y (constant_regular S) (constant_regular _)
    hy hy (constant_equal_cross _ _ (orientation_odd m hm)) (cross_refl _ _ hy)
  exact cross_trans _ _ _ _ _ _ mid (GaussianNamedRealOrderLinear.minus_product_cross _ _ hy)

private theorem negative_zero_point :
    Γ ⊢[PRAAx] crossEquivalent (negativeF C) C (negativeData (zeroPoint : PTm n)) zeroPoint := by
  have z : Γ ⊢[PRAAx] (zeroPoint : PTm n) ≐ qzero :=
    (GaussianStirlingOddCoefficients.fraction_embed zero one (le_refl one)).eqSymm.eqTrans RationalGaussianEmbedding.embed_zero
  have q : Γ ⊢[PRAAx] qsub qzero zeroPoint ≐ zeroPoint :=
    (qsub_congr (.eqRefl _) z).eqTrans
      ((GaussianCoefficientNormOrder.qsub_self _).eqTrans z.eqSymm)
  exact cross_trans _ _ _ _ _ _ (negative_constant _) (constant_equal_cross _ _ q)

private theorem negative_correction (m : ℕ) (hm : Odd m) (A B : PTm n) :
    Γ ⊢[PRAAx] crossEquivalent (negativeF C) C (negativeData (correction m A B)) (orientedCap m A B) := by
  let z := correction m A B
  have v : Γ ⊢[PRAAx] qsub qzero z ≐ qnegative z := qzero_add _ (qnegative_canonical z)
  exact cross_trans _ _ _ _ _ _ (negative_constant z)
    (constant_equal_cross _ _ (v.eqTrans (odd_cap m hm A B).eqSymm))

theorem odd_bracket (m : ℕ) (hm : Odd m) (A B x : PTm n) (hs : Γ ⊢[PRAAx] source A B) :
    Γ ⊢[PRAAx] strictOrder C errorF (correction m A B) (errorData m A B x) ⋏
      strictOrder errorF C (errorData m A B x) zeroPoint := by
  let y := errorData m A B x
  let z := correction m A B
  have b := original_strict_oriented_bracket m A B x hs
  have o := oriented_odd m hm A B x hs
  have c := negative_correction (Γ := Γ) m hm A B
  have d := strict_transport _ _ _ _ _ _ _ _ negative_zero_point o b.andE₁
  have u := strict_transport _ _ _ _ _ _ _ _ (cross_symm _ _ _ _ o) (cross_symm _ _ _ _ c) b.andE₂
  have h := error_regular m A B x hs
  exact .andI (GaussianNamedRealOrderLinear.reflect_negative_strict C errorF z y (constant_regular _) h u)
    (GaussianNamedRealOrderLinear.reflect_negative_strict errorF C y zeroPoint h (constant_regular _) d)

theorem actual_even_log_Stirling_bracket_closed (m : ℕ) (hm : Even m) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3 (source (var 0) (var 1) ⟶
      strictOrder C errorF zeroPoint (errorData m (var 0) (var 1) (var 2)) ⋏
        strictOrder errorF C (errorData m (var 0) (var 1) (var 2)) (correction m (var 0) (var 1))) :=
  closeUniv 3 (.impI (even_bracket m hm _ _ _ Prf.hyp0))

theorem actual_odd_log_Stirling_bracket_closed (m : ℕ) (hm : Odd m) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3 (source (var 0) (var 1) ⟶
      strictOrder C errorF (correction m (var 0) (var 1)) (errorData m (var 0) (var 1) (var 2)) ⋏
        strictOrder errorF C (errorData m (var 0) (var 1) (var 2)) zeroPoint) :=
  closeUniv 3 (.impI (odd_bracket m hm _ _ _ Prf.hyp0))

end LeanProofs.IPRA.Analysis.GaussianStirlingAllOrderSignedParity
