import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicExactEmbeddingCap
import IPRADerivations.Analysis.Polynomials.RootFinding.Characteristic.GaussianCharacteristicSensitivity
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Analysis.Polynomials.Horner.GaussianReciprocalHorner
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicReduction
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantVariation

/-! Reduce a polynomial determinant modulo the monic polynomial
defining the field. At a solver sample the quotient contributes
at most its Horner bound times the monic residual. Add the entry
variation of a comparison matrix at the same point. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Analysis.RationalDeterminantRemainder

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open GaussianCharacteristicFactorBounds (entryBounds entryDistances)
open GaussianCharacteristicSensitivity (sensitivity)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianExactMonicSampleSeparation (sourceRadius)
open GaussianPolynomialDeterminant (determinant determinant_length)
open GaussianPolynomialDeterminantTerms (tableShape)
open GaussianPolynomialMonicCompanion (monic_length monic_head values)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalHorner (evaluate qadd qmul qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalMonicReduction (reducedRemainder reducedQuotient reduction_evaluation)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qadd_congr)
open GaussianRationalVariableHornerBudget (size size_prefix denominator_positive)
open GaussianReciprocalHorner (qadd_commutative)
open GaussianScalarDeterminant (scalarDet evaluatedTable determinant_evaluation_specialization)
open GaussianScalarDeterminantVariation (determinant_distance)
open RationalGaussianEmbedding (embed scalarZero)
open RationalMonicExactEmbeddingCap (polynomial residualNumerator)
open RationalMonicVandermondeResidual (coefficientRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "length" => Foundations.SequenceComposition.length

def coefficients (G m : PTm n) := values (coefficientRows G m) m (embed scalarZero)

def quotient (F m A k d : PTm n) :=
  reducedQuotient (polynomial F m) (determinant A k d) m (k*d)

def remainder (F m A k d : PTm n) :=
  reducedRemainder (polynomial F m) (determinant A k d) m (k*d)

def residual (F m A k d : PTm n) :=
  let H := quotient F m A k d
  residualNumerator F m * size H (sourceRadius (polynomial F m)) (length H)

def error (F m A k d L E : PTm n) := residual F m A k d+sensitivity k L*E

theorem division (F m A k d w : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] evaluate (determinant A k d) w ≐
      qadd (evaluate (remainder F m A k d) w)
        (qmul (evaluate (polynomial F m) w) (evaluate (quotient F m A k d) w)) :=
  (reduction_evaluation (polynomial F m) (determinant A k d) m (k*d) w hm
    (monic_length (coefficientRows F m) m (embed scalarZero))
    (monic_head (coefficientRows F m) m (embed scalarZero)) (determinant_length A k d)).eqTrans
    (qadd_commutative _ _)

theorem horner (H R w : PTm n) (hw : Γ ⊢[PRAAx] bounded w R one) :
    Γ ⊢[PRAAx] bounded (evaluate H w) (size H R (length H)) one := by
  have cap := size_prefix H R w (length H) hw (le_refl _)
  exact bounded_radius_mono _ _ _ _ _ (denominator_positive H) (le_refl _)
    (mul_le_mul_left _ (denominator_positive H)) cap

private theorem difference (f g x y C D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] f ≐ qadd g (qmul x y))
    (cap : Γ ⊢[PRAAx] bounded (qmul x y) C D) :
    Γ ⊢[PRAAx] distanceBounded g f C D := by
  apply distance_symmetric _ _ _ _ hD
  refine distance_congr h.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) ?_
  exact bound_congr (qadd_sub_cancel g (qmul x y) (qmul_canonical _ _)).eqSymm (.eqRefl _) (.eqRefl _) cap

theorem at_root (F G m A k d w t : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (shape : Γ ⊢[PRAAx] tableShape A k d)
    (rem : Γ ⊢[PRAAx] coefficients G m ≐ remainder F m A k d)
    (hw : Γ ⊢[PRAAx] bounded w (sourceRadius (polynomial F m)) one)
    (root : Γ ⊢[PRAAx] bounded (evaluate (polynomial F m) w) (residualNumerator F m) (unit t)) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (coefficients G m) w) (scalarDet (evaluatedTable A k w) k)
      (residual F m A k d) (unit t) := by
  have cap := bounded_product_one_right (unit_positive t) root (horner (quotient F m A k d) _ w hw)
  have eq : Γ ⊢[PRAAx] evaluate (coefficients G m) w ≐ evaluate (remainder F m A k d) w := by
    ipra_congr (evaluate (var 0) (var 1) : PTm 2) with [rem,.eqRefl w]
  exact distance_congr eq.eqSymm (determinant_evaluation_specialization A k d w shape)
    (.eqRefl _) (.eqRefl _) (difference _ _ _ _ _ _ (unit_positive t) (division F m A k d w hm) cap)

theorem compare (F G m A k d w t X L E : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (shape : Γ ⊢[PRAAx] tableShape A k d)
    (rem : Γ ⊢[PRAAx] coefficients G m ≐ remainder F m A k d)
    (hw : Γ ⊢[PRAAx] bounded w (sourceRadius (polynomial F m)) one)
    (root : Γ ⊢[PRAAx] bounded (evaluate (polynomial F m) w) (residualNumerator F m) (unit t))
    (left : Γ ⊢[PRAAx] entryBounds (evaluatedTable A k w) k L)
    (right : Γ ⊢[PRAAx] entryBounds X k L)
    (near : Γ ⊢[PRAAx] entryDistances (evaluatedTable A k w) X k E (unit t)) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (coefficients G m) w) (scalarDet X k)
      (error F m A k d L E) (unit t) :=
  distance_triangle_same _ _ _ _ _ _ (unit_positive t)
    (at_root F G m A k d w t hm shape rem hw root)
    (determinant_distance _ _ _ _ _ _ (unit_positive t) left right near)

#print axioms division
#print axioms compare

end LeanProofs.IPRA.Analysis.RationalDeterminantRemainder
