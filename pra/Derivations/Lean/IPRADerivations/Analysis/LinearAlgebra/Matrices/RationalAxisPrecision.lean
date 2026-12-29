import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStandardColumns
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionCongruence
import IPRADerivations.Foundations.SequenceDefaults

/-! # Testing a matrix congruence on the standard columns

The difference of the two images of an axis is the corresponding
column of the difference. No integrality of the maps is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalColumnList

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_clamped clamped_lt)
open LeanProofs.IPRA.Foundations.Table (subst_cell table_row_length)
open RationalCyclicAction (standard_column)
open RationalDeterminantPrimeIntegral (subst_integral)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matMul_sub_left)
open RationalMatrixValuation (modAt subst_modAt bound boundRow cell_bound of_equal)
open RationalOrthogonalBasis (colVec_at)
open RationalPrimeSumFloor (subst_atLeast floor_of_equal)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k A B r m : PTm n}

def sameOnAxesAt (p k A B r m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    let v := axis (Syn.shift m) (var 0)
    let f := fun X => matMul (Syn.shift X) v (Syn.shift r) (Syn.shift m) one
    modAt (Syn.shift p) (Syn.shift k) (f A) (f B) (Syn.shift r) one)

ipra_subst sameOnAxesAt [Syn.shift_subst,Syn.subst_shift,subst_modAt,subst_matMul,subst_axis]

theorem sameOnAxesAt.equal (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] sameOnAxesAt p k A B r m) :
    Γ ⊢[PRAAx] modAt p k A B r m := by
  unfold modAt bound boundRow
  ipra_enter [hi,hj] with [hp,h] using [subst_prime,subst_sameOnAxesAt,subst_matSub,
    subst_cell,subst_atLeast]
  ipra_scope [i,j] _ _ shifting [A,B,r,m]
  ipra_specialize h at j as e with [hj] using [sameOnAxesAt,subst_modAt,subst_matMul,subst_axis]
  let D := matSub A' B' r' m'
  have eq := matEq_trans (matEq_symm (standard_column D r' m' j hj))
    (matMul_sub_left A' B' (axis m' j) r' m' one)
  exact floor_of_equal _ _ _ _ hp (rationalEq_of_eq (colVec_at D r' j i hi).eqSymm)
    (cell_bound (of_equal hp eq e) hi (j := zero) (le_refl one))

/-- Even an index past the end decodes to an integral column. -/
theorem axis_integral (m j : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (axis m j) m one := by
  unfold integralRect integralRectRow
  ipra_enter [hi,hc] with [hp] using [subst_prime,subst_axis,subst_integral,subst_cell]
  ipra_scope [i,c] _ Δ shifting [p,m,j]
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ i) hi)
  have len : Δ ⊢[PRAAx] length (entry (identityMat m') i) ≐ m' := by
    unfold identityMat
    exact table_row_length _ _ _ _ _ hi
  have e := (colVec_at (identityMat m') m' j' i hi).eqTrans (entry_clamped len pos j')
  ipra_rw [Order.eq_zero_of_lt_one hc] using [subst_integral,subst_cell]
  exact integral_congr (.eqRefl _) e.eqSymm
    (integralRect_at (integralRect_identityMat p' m' hp) hi (clamped_lt pos j'))

#print axioms sameOnAxesAt.equal
#print axioms axis_integral

end LeanProofs.IPRA.Analysis.RationalColumnList
