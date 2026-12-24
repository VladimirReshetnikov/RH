import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEmbeddedLength
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDigitColumns
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDigitGap
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPositiveDefiniteEquivalence

/-! # A nonzero bounded difference of two digit columns

Using base R+1 keeps each coordinate of the difference in
the interval [−R,R], inclusive of both endpoints. -/

set_option autoImplicit false
set_option maxHeartbeats 810000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalDigitColumns

open_ipra
open LeanProofs.IPRA.Foundations.Table (subst_cell)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open GaussianRationalMetric (subst_bounded)
open RationalDeterminantPrimeIntegral (integerRow)
open RationalDigitGap (integer_of_natCode cell_bound eq_of_zero)
open RationalDivision (rationalEq_of_eq)
open RationalEmbeddedLength (entries)
open RationalGaussianEmbedding (subst_embed)
open RationalIntegralBlocks (integerRect integer_add integer_neg)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalOrthogonalBasis (vecZero subst_vecZero)
open RationalPositiveDefiniteEquivalence (vecZero_at)
open RationalSupMetric (subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m b z w : PTm n}

theorem integer (m b z : PTm n) :
    Γ ⊢[PRAAx] integerRect (column m b z) m one := by
  unfold integerRect integerRow
  ipra_enter [hi,hj] using [subst_cell,subst_denominatorOf,subst_column]
  exact integer_of_natCode (cell_read _ _ hi hj)

def difference (m b z w : PTm n) :=
  matSub (column m b z) (column m b w) m one

ipra_subst difference [subst_matSub,subst_column]

theorem difference_integer (m b z w : PTm n) :
    Γ ⊢[PRAAx] integerRect (difference m b z w) m one :=
  integer_add (integer m b z) (integer_neg (integer m b w))

theorem difference_bound (m r z w : PTm n) :
    Γ ⊢[PRAAx] entries (difference m (succ r) z w) m one r := by
  unfold entries RationalEmbeddedLength.column
  ipra_enter [hj,hi] using [subst_bounded,subst_embed,subst_cell,subst_difference]
  exact cell_bound hi hj (rationalEq_of_eq (cell_read _ _ hi hj))
    (rationalEq_of_eq (cell_read _ _ hi hj)) (digit_le _ _ _) (digit_le _ _ _)

theorem eq_of_difference_zero (hb : Γ ⊢[PRAAx] le one b)
    (hz : Γ ⊢[PRAAx] lt z (pw b m)) (hw : Γ ⊢[PRAAx] lt w (pw b m))
    (h : Γ ⊢[PRAAx] vecZero (difference m b z w) m) :
    Γ ⊢[PRAAx] z ≐ w := by
  have same : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      dg (Syn.shift b) (var 0) (Syn.shift z) ≐ dg (Syn.shift b) (var 0) (Syn.shift w)) := by
    ipra_enter [hi] with [h] using [subst_vecZero,subst_difference,dg]
    exact eq_of_zero hi (le_refl one) (rationalEq_of_eq (cell_read _ _ hi (le_refl one)))
      (rationalEq_of_eq (cell_read _ _ hi (le_refl one))) (vecZero_at h hi)
  exact word_eq hb hz hw (same.allOpen.wk.impE .hyp0)

theorem difference_nonzero (hb : Γ ⊢[PRAAx] le one b)
    (ltzw : Γ ⊢[PRAAx] lt z w) (hw : Γ ⊢[PRAAx] lt w (pw b m)) :
    Γ ⊢[PRAAx] neg (vecZero (difference m b z w) m) :=
  .impI ((Common.ne_of_lt ltzw).wk.impE
    (eq_of_difference_zero hb.wk (lt_of_lt_of_le ltzw (le_of_lt hw)).wk hw.wk .hyp0))

#print axioms integer
#print axioms difference_integer
#print axioms difference_bound
#print axioms eq_of_difference_zero
#print axioms difference_nonzero

end LeanProofs.IPRA.Analysis.RationalDigitColumns
