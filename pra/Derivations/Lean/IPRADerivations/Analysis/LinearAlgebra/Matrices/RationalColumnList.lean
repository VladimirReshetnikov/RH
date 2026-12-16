import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralBlocks
import IPRADerivations.Core.Descent

/-! # Packing a list of rational column vectors into a rectangular matrix -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalColumnList

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans subtract_congr)
open RationalIntegralBlocks (integerRect subst_integerRect integer_at)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_at subst_matSub)
open RationalOrthogonalBasis (colVec subst_colVec colVec_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D : PTm 2} {i j x y z b N p : PTm n}
open RationalSupMetric (denominatorOf subst_denominatorOf)
open RationalDeterminantPrimeIntegral (integerRow)

def body (D : PTm 2) : PTm 3 := cell (inst2 D (var 1) (var 2)) (var 0) zero
def pack (D : PTm 2) (b N x : PTm n) := table (body D) b N x

ipra_subst pack

theorem read (D : PTm 2) (x : PTm n) (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (pack D b N x) i j ≐ cell (inst2 D j x) i zero := by
  simpa [pack,body,subst_cell,subst_inst2] using table_lookup (body D) b N x i j hi hj

open private lt_one_eq_zero from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

private theorem read_col (D : PTm 2) (x : PTm n) (hi : Γ ⊢[PRAAx] lt i b)
    (hj : Γ ⊢[PRAAx] lt j N) {k : PTm n} (hk : Γ ⊢[PRAAx] lt k one) :
    Γ ⊢[PRAAx] rationalEq (cell (colVec (pack D b N x) b j) i k) (cell (inst2 D j x) i k) := by
  have e : Γ ⊢[PRAAx] k ≐ zero := lt_one_eq_zero hk
  ipra_rw [e] using [subst_cell,subst_rationalEq]
  exact rationalEq_of_eq ((colVec_at _ b j i hi).eqTrans (read D x hi hj))

theorem column (D : PTm 2) (b x : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (colVec (pack D b N x) b j) (inst2 D j x) b one := by
  unfold matEq matEqRow
  ipra_enter [hi,hk] with [hj] using [subst_cell,subst_rationalEq,subst_colVec,subst_pack]
  exact read_col D _ hi hj hk

def integralList (D : PTm 2) (b N x : PTm n) := Fm.all (lt (var 0) (Syn.shift N) ⟶
    integerRect (inst2 D (var 0) (Syn.shift x)) (Syn.shift b) one)

ipra_subst integralList [Syn.shift_subst,Syn.subst_shift,subst_integerRect]

private theorem entry (h : Γ ⊢[PRAAx] integralList D b N x)
    (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] denominatorOf (cell (pack D b N x) i j) ≐ one := by
  ipra_rw [read D x hi hj] using [subst_denominatorOf]
  refine integer_at ?_ hi (le_refl one)
  ipra_elim h at j with [hj] using [integralList,subst_integerRect]

theorem integral (h : Γ ⊢[PRAAx] integralList D b N x) :
    Γ ⊢[PRAAx] integerRect (pack D b N x) b N := by
  unfold integerRect integerRow
  ipra_enter [hi,hj] with [h] using [subst_integralList,subst_integerRect,subst_cell,subst_denominatorOf,subst_pack]
  exact entry h hi hj

#print axioms integral
#print axioms column

end LeanProofs.IPRA.Analysis.RationalColumnList
