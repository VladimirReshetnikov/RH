import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalL1Algebra
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalAbsoluteEmbedding
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOrderLaws

/-! # Scalar triangle inequalities for rational codes

Embedding into the real axis transfers the Gaussian one-norm triangle
inequality to arbitrary rational observations, including unreduced inputs. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalAbsoluteProduct

open_ipra
open GaussianRationalL1 (scalarAbs nonnegative_of_representation scalar_abs_represents)
open GaussianRationalL1Algebra (qL1_add)
open GaussianRationalSyntheticBounds (qL1_congr)
open RationalArgmin (rationalLE rationalLE_congr denominator_positive)
open RationalArithmetic (add)
open RationalDivision (subtract add_subtract_cancel_left rationalEq_recode rationalEq_add_congr
  rationalEq_of_eq rationalEq_trans)
open RationalGaussianEmbedding (embed embed_add abs_embed scalarZero)
open RationalOrderLaws (rationalLE_of_rationalEq rationalLE_of_rationalEq_left)
open RationalRepresentationOrder (rationalLE_zero_of_nonneg_num)
open RationalRepresentations (represents_self)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem abs_nonnegative (x : PTm n) : Γ ⊢[PRAAx] rationalLE scalarZero (scalarAbs x) :=
  rationalLE_zero_of_nonneg_num (nonnegative_of_representation _ _ _ (denominator_positive x)
    (scalar_abs_represents x _ _ (represents_self x)))

theorem abs_add (x y : PTm n) : Γ ⊢[PRAAx]
    rationalLE (scalarAbs (add x y)) (add (scalarAbs x) (scalarAbs y)) := by
  refine rationalLE_of_rationalEq (abs_embed _) (rationalEq_add_congr (abs_embed _) (abs_embed _)) ?_
  exact rationalLE_congr (qL1_congr (embed_add x y).eqSymm) (.eqRefl _)
    (qL1_add (embed x) (embed y))

theorem abs_le_add_difference (x y : PTm n) : Γ ⊢[PRAAx]
    rationalLE (scalarAbs x) (add (scalarAbs y) (scalarAbs (subtract x y))) :=
  rationalLE_of_rationalEq_left (abs_congr (rationalEq_trans
    (rationalEq_of_eq (add_subtract_cancel_left y x)) (rationalEq_recode x))) (abs_add y _)

#print axioms abs_nonnegative
#print axioms abs_add
#print axioms abs_le_add_difference

end LeanProofs.IPRA.Analysis.RationalAbsoluteProduct
