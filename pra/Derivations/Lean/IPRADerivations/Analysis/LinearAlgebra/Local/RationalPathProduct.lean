import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPathScore
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGaugeStep
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBasisHeight
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStarDifference

/-! # Multiplication bounds for the path score

Associativity lets the same coefficient estimate control both
terms in the score. Thus neither the path parameter nor the
initial column occurs in the bounds for a minimizing column. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalGaugeMinimum

open_ipra
open LeanProofs.IPRA.Foundations.RangeMaximum (maxT_le le_maxT_l le_maxT_r)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalColumnHeight (height height_congr height_pos)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralAdjugate (adj)
open RationalIntegralBlocks (integerBasis integerRect integer_regular)
open RationalIntegralRepresentation (factor norm integer_product height_product norm_nonzero)
open RationalMatrixAlgebra (matMul)
open RationalOrthogonalBasis (vecZero)
open RationalSelectedTests (algMul_assoc)
open RationalStarAlgebraTraceForm (regRep isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D a X Y M t b : PTm n}

theorem score_product (M t : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (cap : Γ ⊢[PRAAx] boundedEntries E d d D)
    (ia : Γ ⊢[PRAAx] integerRect a d one) (ix : Γ ⊢[PRAAx] integerRect X d one) :
    upper Γ (score (regRep E d a) d M t) (regRep E d X) d (factor d D)
      (score (regRep E d a) d M t X) := by
  intro W iw
  have scaled (c : PTm n) {x y : PTm n} (h : Γ ⊢[PRAAx] le y (factor d D * height W d * x)) :
      Γ ⊢[PRAAx] le (c*y) (factor d D * height W d * (c*x)) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left c h)
  have ax := integer_product base ia ix
  have assoc := height_congr (integer_product base ax iw)
    (integer_product base ia (integer_product base ix iw)) (algMul_assoc alg.andE₁ a X W)
  exact maxT_le
    (le_trans (scaled M (height_product alg base cap ix iw)) (mul_le_mul_left _ (le_maxT_l _ _)))
    (le_trans (scaled t (le_congr assoc (.eqRefl _) (height_product alg base cap ax iw)))
      (mul_le_mul_left _ (le_maxT_r _ _)))

theorem path_norm (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (cap : Γ ⊢[PRAAx] boundedEntries E d d D)
    (ia : Γ ⊢[PRAAx] integerRect a d one) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (hd : Γ ⊢[PRAAx] le one d) (hm : Γ ⊢[PRAAx] le one M)
    (live : Γ ⊢[PRAAx] neg (vecZero X d))
    (least : lower Γ (score (regRep E d a) d M t) d (score (regRep E d a) d M t X)) :
    Γ ⊢[PRAAx] le (norm E d X) (pw (factor d D) d) :=
  determinant_bound (score_gauge M t (integer_regular base ia))
    (integer_regular base ix) (norm_nonzero field live) hd
    (le_trans (height_pos live) (height_le_score _ _ _ _ hm))
    (score_product M t field.andE₁ base cap ia ix) least

theorem path_step (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (cap : Γ ⊢[PRAAx] boundedEntries E d d D)
    (ia : Γ ⊢[PRAAx] integerRect a d one) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (hd : Γ ⊢[PRAAx] le one d) (hm : Γ ⊢[PRAAx] le one M)
    (live : Γ ⊢[PRAAx] neg (vecZero X d))
    (least : lower Γ (score (regRep E d a) d M t) d (score (regRep E d a) d M t X))
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (hb : Γ ⊢[PRAAx] le one b)
    (hy : Γ ⊢[PRAAx] le (score (regRep E d a) d M t Y) (b * score (regRep E d a) d M t X)) :
    Γ ⊢[PRAAx] le (height (matMul (adj (regRep E d X) d) Y d d one) d)
      (stepBound d (factor d D) b) :=
  step_height (score_gauge M t (integer_regular base ia))
    (integer_regular base ix) (norm_nonzero field live) hd
    (le_trans (height_pos live) (height_le_score _ _ _ _ hm))
    (score_product M t field.andE₁ base cap ia ix) least iy hb hy

#print axioms score_product
#print axioms path_norm
#print axioms path_step

end LeanProofs.IPRA.Analysis.RationalGaugeMinimum
