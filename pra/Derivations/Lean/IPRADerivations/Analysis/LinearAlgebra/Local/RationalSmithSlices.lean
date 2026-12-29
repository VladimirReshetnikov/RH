import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSmithCut
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionCancel
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalValuationProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixSlices

/-! # Precision on the two sides of a Smith cut

In a product with the Smith form on the right, cancel a visible
diagonal factor column by column. On the other side of the cut
all the remaining rows of the Smith form vanish to the stated precision. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalSmithCut

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArithmetic (multiply subst_multiply)
open RationalBlockMatrices (subMat subst_subMat subMat_at)
open RationalDivision (multiply_eq_zero_right rationalEq_of_eq)
open RationalLocalLattice (subMat_zero_at)
open RationalLocalSmith
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalPrimeSumFloor (atLeast subst_atLeast floor_of_equal)
open RationalPrimeValuationOrder (atLeast_cancel_visible_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m A X D N k r i j : PTm n}

theorem diagonal_product (X : PTm n) (d : Γ ⊢[PRAAx] isDiagMat D m)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (matMul X D r m m) i j ≐ multiply (cell X i j) (cell D j j) := by
  refine matMul_cell_single hi hj hj ?_
  ipra_enter [hu,ne] with [hj,d] using [subst_isDiagMat,subst_multiply,subst_cell]
  exact multiply_eq_zero_right (isDiagMat_at d hu hj ne)

theorem visible_entry (hp : Γ ⊢[PRAAx] prime p) (d : Γ ⊢[PRAAx] isDiagMat D m)
    (h : Γ ⊢[PRAAx] bound p (matMul X D r m m) r m (ZT.ofNat (N+k)))
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j m)
    (miss : Γ ⊢[PRAAx] neg (atLeast p (ZT.ofNat N) (cell D j j))) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat k) (cell X i j) :=
  atLeast_cancel_visible_right hp miss (floor_of_equal _ _ _ _ hp
    (rationalEq_of_eq (diagonal_product X d hi hj).eqSymm) (cell_bound h hi hj))

theorem leading_columns (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] integralRect p A m m)
    (h : Γ ⊢[PRAAx] bound p (matMul X (smithS p A m m) r m m) r m (ZT.ofNat (N+k))) :
    Γ ⊢[PRAAx] bound p (subMat X zero zero r (cut p A m N)) r (cut p A m N) (ZT.ofNat k) := by
  unfold bound boundRow
  ipra_enter [hi,hj] with [hp,a,h] using [subst_prime,subst_integralRect,subst_bound,subst_atLeast,
    subst_cell,subst_matMul,subst_smithS,subst_subMat,subst_cut]
  have d := isDiagMat_smithS _ _ _ hp a
  have hj' := lt_of_lt_of_le hj (cut_le _ _ _ _)
  exact floor_of_equal _ _ _ _ hp (rationalEq_of_eq (subMat_zero_at _ _ _ _ _ hi hj))
    (visible_entry hp d h hi hj' (before hj))

theorem trailing_rows (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] integralRect p A m m)
    (fit : Γ ⊢[PRAAx] le (cut p A m N + r) m) :
    Γ ⊢[PRAAx] bound p (subMat (smithS p A m m) (cut p A m N) zero r m) r m (ZT.ofNat N) := by
  unfold bound boundRow
  ipra_enter [hi,hj] with [hp,a,fit] using [subst_prime,subst_integralRect,subst_atLeast,
    subst_cell,subst_smithS,subst_subMat,subst_cut]
  have hi' := lt_of_lt_of_le (Order.add_lt_add_left _ hi) fit
  refine floor_of_equal _ _ _ _ hp (rationalEq_of_eq ((subMat_at _ _ _ _ _ _ _ hi hj).eqTrans
    (cell_congr (.eqRefl _) (.eqRefl _) (zero_add _)))) ?_
  exact tail_entry hp a hi' hj (le_add_right _ _)

#print axioms diagonal_product
#print axioms visible_entry
#print axioms leading_columns
#print axioms trailing_rows

end LeanProofs.IPRA.Analysis.RationalSmithCut
