import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOrthogonalDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualRetraction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageDirectSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLoewnerAndFischer
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRectangularBlocks

/-! # Integer extensions along an integral isometry

The transpose already retracts an integral isometry, so a prescribed
integral map on its domain extends without any new denominators.
In dimension one every reduced orthogonal block is integral.
-/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalIntegralBlocks

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self' gcd_greatest' eq_one_of_dvd_one)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalL1 (scalarAbs scalar_abs_represents)
open GaussianRationalMetric (comparison_to_cleared)
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open RationalAbsoluteProduct (abs_congr)
open RationalArgmin (rationalEq eq_le denominator_positive)
open RationalDivision (rationalEq_trans rationalEq_symm)
open RationalDualRetraction (integer_transpose)
open RationalImageIntersection (rectBlocks subst_rectBlocks rectBlocks_zero rectBlocks_succ directSum_integer)
open RationalLoewnerAndFischer (determinant_one)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalNormalForm (wellFormed)
open RationalOrthogonalDeterminant (abs_det)
open RationalRepresentations (represents_self)
open RationalSupMetric (numeratorOf denominatorOf subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x A U b m s N : PTm n}

theorem denominator_of_abs_unit (wf : Γ ⊢[PRAAx] wellFormed x)
    (h : Γ ⊢[PRAAx] rationalEq (scalarAbs x) (natCode one)) :
    Γ ⊢[PRAAx] denominatorOf x ≐ one := by
  have a := scalar_abs_represents x _ _ (represents_self (Γ := Γ) x)
  have o := natCode_represents (Γ := Γ) one
  have up := comparison_to_cleared _ _ _ _ _ _ a o (eq_le h)
  have lo := comparison_to_cleared _ _ _ _ _ _ o a (eq_le (rationalEq_symm h))
  have eq : Γ ⊢[PRAAx] zabs (numeratorOf x) ≐ denominatorOf x :=
    le_antisymm (le_congr (one_mul _) (one_mul _) up)
      (le_congr (Common.mul_one_right _) (Common.mul_one_right _) lo)
  have pos := Common.pos_of_one_le (denominator_positive (Γ := Γ) x)
  have d := dvd_self' pos
  exact eq_one_of_dvd_one pos (dvd_congr wf.andE₂.andE₂
    (gcd_greatest' pos (dvd_congr eq.eqSymm d) d))

theorem orthogonal_singleton (wf : Γ ⊢[PRAAx] wellFormedRect A one one)
    (h : Γ ⊢[PRAAx] matEq (metricGram (identityMat one) A one one) (identityMat one) one one) :
    Γ ⊢[PRAAx] integerRect A one one := by
  have orth := matEq_trans (matEq_symm (matMul_congr_left A one one one
    (matMul_id_right (transpose A one one) one one))) h
  have t : Γ ⊢[PRAAx] lt zero one := le_refl one
  have den := denominator_of_abs_unit (wellFormedRect_at wf t t)
    (rationalEq_trans (abs_congr (rationalEq_symm (determinant_one A))) (abs_det A one orth))
  unfold integerRect RationalDeterminantPrimeIntegral.integerRow
  ipra_enter [hi,hj] with [den] using [subst_cell,subst_denominatorOf]
  ipra_rw [le_antisymm (Order.le_of_lt_succ hi) (zero_le _),
    le_antisymm (Order.le_of_lt_succ hj) (zero_le _)] using [subst_cell,subst_denominatorOf]
  exact den

def integerBlockList (A b m N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ integerRect (entry (Syn.shift A) (var 0))
    (Syn.shift b) (Syn.shift m))

ipra_subst integerBlockList [Syn.subst_shift,Syn.shift_subst,subst_integerRect,subst_entry]

theorem integerBlockList_at {i : PTm n} (h : Γ ⊢[PRAAx] integerBlockList A b m N)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] integerRect (entry A i) b m := by
  ipra_elim h at i with [hi] using [integerBlockList,subst_integerRect,subst_entry]

theorem integer_rectBlocks (h : Γ ⊢[PRAAx] integerBlockList A b m N) :
    Γ ⊢[PRAAx] integerRect (rectBlocks A b m N) (N*b) (N*m) := by
  ipra_binduct_upto N using [subst_integerRect,subst_rectBlocks]
  · ipra_rw [rectBlocks_zero,zero_mul,zero_mul] using [subst_integerRect]
    exact integer_zero _ _
  · ipra_step [ih,hi] with [h] using [subst_integerBlockList,subst_integerRect,subst_rectBlocks]
    ipra_rw [rectBlocks_succ,succ_mul,succ_mul] using [subst_integerRect]
    exact directSum_integer ih (integerBlockList_at h hi)

theorem extend_isometry (a : Γ ⊢[PRAAx] integerRect A m s)
    (u : Γ ⊢[PRAAx] integerRect U b s)
    (iso : Γ ⊢[PRAAx] matEq (metricGram (identityMat b) U b s) (identityMat s) s s) :
    let E := matMul A (transpose U b s) m s b
    Γ ⊢[PRAAx] integerRect E m b ⋏ matEq A (matMul E U m b s) m s := by
  have ortho := matEq_trans (matEq_symm (matMul_congr_left U s b s
    (matMul_id_right (transpose U b s) s b))) iso
  exact .andI (integer_mul a (integer_transpose u))
    (matEq_symm (matEq_trans (matMul_assoc _ _ _ _ _ _ _)
      (matEq_trans (matMul_congr_right A m s s ortho) (matMul_id_right _ _ _))))

#print axioms denominator_of_abs_unit
#print axioms orthogonal_singleton
#print axioms integer_rectBlocks
#print axioms extend_isometry

end LeanProofs.IPRA.Analysis.RationalIntegralBlocks
