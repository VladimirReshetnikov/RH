import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRegularValuation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockRegularEquality

/-! # Local integrality from the images of algebra units

When the first basis element is the unit, one column per block column
gives the coordinates of every regular block. An integral multiplication
table extends their valuation bound to all entries. Only the final step
from valuations to stored denominators needs normalized entries. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat isBlockAlgMat_at
  unitBlockColumn unitBlockColumn_coords)
open RationalBlockSchur (blk blk_at)
open RationalDivision (rationalEq_of_eq)
open RationalIntegralBlocks (integerBasis subst_integerBasis)
open RationalKroneckerProduct (kron_quo_lt)
open RationalBlockMatrices (subMat subst_subMat subMat_at)
open RationalMatrixAlgebra
open RationalPrimeSumFloor (subst_atLeast floor_of_equal)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a h u v A i j : PTm n}

def integralUnitColumns (p A u v h : PTm n) :=
  let s := fun r : PTm n => Syn.shift r
  Fm.all (lt (var 0) (s v) ⟶ integralRect (s p)
    (matMul (s A) (stdCol (s v*s h) (var 0*s h)) (s u*s h) (s v*s h) one) (s u*s h) one)

ipra_subst integralUnitColumns [subst_integralRect,subst_matMul,subst_stdCol]

theorem integralUnitColumns_at (cols : Γ ⊢[PRAAx] integralUnitColumns p A u v h)
    (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] integralRect p (matMul A (stdCol (v*h) (j*h)) (u*h) (v*h) one) (u*h) one := by
  ipra_elim cols at j with [hj] using [integralUnitColumns,subst_integralRect,subst_matMul,subst_stdCol]

theorem subMat_bound {r c m k M K : PTm n} {s : ZT n}
    (hp : Γ ⊢[PRAAx] prime p) (hr : Γ ⊢[PRAAx] le (r+m) M) (hc : Γ ⊢[PRAAx] le (c+k) K)
    (val : Γ ⊢[PRAAx] bound p A M K s) : Γ ⊢[PRAAx] bound p (subMat A r c m k) m k s := by
  unfold bound boundRow
  ipra_enter [hi,hj] with [hp,hr,hc,val] using [subst_prime,subst_bound,subst_atLeast,subst_cell,
    subst_subMat]
  refine floor_of_equal _ _ _ _ hp (rationalEq_of_eq (subMat_at _ _ _ _ _ _ _ hi hj)) ?_
  exact cell_bound val (lt_of_lt_of_le (Order.add_lt_add_left _ hi) hr)
    (lt_of_lt_of_le (Order.add_lt_add_left _ hj) hc)

theorem block_bound_of_unit_value {s : ZT n} (hp : Γ ⊢[PRAAx] prime p)
    (basis : Γ ⊢[PRAAx] integerBasis E h) (hh : Γ ⊢[PRAAx] le one h)
    (unit : Γ ⊢[PRAAx] matEq a (stdCol h zero) h one)
    (reg : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j v)
    (col : Γ ⊢[PRAAx] bound p (matMul A (stdCol (v*h) (j*h)) (u*h) (v*h) one) (u*h) one s) :
    Γ ⊢[PRAAx] bound p (blk A i j h) h h s := by
  have c : Γ ⊢[PRAAx] bound p (unitBlockColumn A u v h i j) h one s :=
    subMat_bound hp (Order.mul_add_le_mul_of_lt hi)
      (Order.le_of_eq (zero_add one)) col
  exact regular_bound hp basis (isBlockAlgMat_at reg hi hj)
    (of_equal hp (unitBlockColumn_coords A hh unit hi hj) c)

theorem block_bound_of_unit_column (hp : Γ ⊢[PRAAx] prime p)
    (basis : Γ ⊢[PRAAx] integerBasis E h) (hh : Γ ⊢[PRAAx] le one h)
    (unit : Γ ⊢[PRAAx] matEq a (stdCol h zero) h one)
    (reg : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j v)
    (col : Γ ⊢[PRAAx] integralRect p (matMul A (stdCol (v*h) (j*h)) (u*h) (v*h) one) (u*h) one) :
    Γ ⊢[PRAAx] bound p (blk A i j h) h h (ZT.ofNat zero) :=
  block_bound_of_unit_value hp basis hh unit reg hi hj (of_integral hp col)

theorem bound_of_unit_columns (hp : Γ ⊢[PRAAx] prime p)
    (basis : Γ ⊢[PRAAx] integerBasis E h) (hh : Γ ⊢[PRAAx] le one h)
    (unit : Γ ⊢[PRAAx] matEq a (stdCol h zero) h one)
    (reg : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (cols : Γ ⊢[PRAAx] integralUnitColumns p A u v h) :
    Γ ⊢[PRAAx] bound p A (u*h) (v*h) (ZT.ofNat zero) := by
  unfold bound boundRow
  ipra_enter [hr,hc] with [hp,basis,hh,unit,reg,cols] using [subst_prime,subst_integerBasis,
    subst_matEq,subst_stdCol,subst_isBlockAlgMat,subst_integralUnitColumns,subst_atLeast,subst_cell]
  ipra_scope [r,c] sh Δ shifting [A]
  have hj := kron_quo_lt hc
  have part := block_bound_of_unit_column hp basis hh unit reg (kron_quo_lt hr) hj
    (integralUnitColumns_at cols hj)
  have dr := div_mod_at (x := r) (Common.pos_of_one_le hh)
  have dc := div_mod_at (x := c) (Common.pos_of_one_le hh)
  have ri := dr.andE₁.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  have cj := dc.andE₁.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  refine floor_of_equal _ _ _ _ hp ?_ (cell_bound part dr.andE₂ dc.andE₂)
  exact rationalEq_of_eq ((cell_congr (.eqRefl A') ri cj).eqTrans
    (blk_at _ _ _ _ _ _ dr.andE₂ dc.andE₂).eqSymm)

theorem integral_of_unit_columns (hp : Γ ⊢[PRAAx] prime p)
    (basis : Γ ⊢[PRAAx] integerBasis E h) (hh : Γ ⊢[PRAAx] le one h)
    (unit : Γ ⊢[PRAAx] matEq a (stdCol h zero) h one)
    (reg : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (wf : Γ ⊢[PRAAx] wellFormedRect A (u*h) (v*h))
    (cols : Γ ⊢[PRAAx] integralUnitColumns p A u v h) :
    Γ ⊢[PRAAx] integralRect p A (u*h) (v*h) :=
  integral_of_bound hp wf (bound_of_unit_columns hp basis hh unit reg cols)

#print axioms subst_integralUnitColumns
#print axioms integralUnitColumns_at
#print axioms subMat_bound
#print axioms block_bound_of_unit_value
#print axioms block_bound_of_unit_column
#print axioms bound_of_unit_columns
#print axioms integral_of_unit_columns

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
