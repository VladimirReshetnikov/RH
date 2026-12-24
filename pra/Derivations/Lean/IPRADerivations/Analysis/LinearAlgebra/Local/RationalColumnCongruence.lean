import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionCongruence
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # Testing a matrix congruence on the standard basis

Congruence on every standard column suffices for a rectangular
matrix, at any prime power and without integrality assumptions. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.Table (subst_cell)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm rationalEq_subtract_congr)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub_at subst_matSub)
open RationalPrimeSumFloor (floor_of_equal subst_atLeast)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol matMul_stdCol colOfMat_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q k A B r m i j : PTm n}

def onColumns (q k A B r m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    modAt (Syn.shift q) (Syn.shift k)
      (matMul (Syn.shift A) (stdCol (Syn.shift m) (var 0)) (Syn.shift r) (Syn.shift m) one)
      (matMul (Syn.shift B) (stdCol (Syn.shift m) (var 0)) (Syn.shift r) (Syn.shift m) one)
      (Syn.shift r) one)

ipra_subst onColumns [subst_modAt,subst_matMul,subst_stdCol]

theorem column_at (cols : Γ ⊢[PRAAx] onColumns q k A B r m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] modAt q k (matMul A (stdCol m j) r m one)
      (matMul B (stdCol m j) r m one) r one := by
  ipra_elim cols at j with [hj] using [onColumns,subst_modAt,subst_matMul,subst_stdCol]

theorem of_columns (hq : Γ ⊢[PRAAx] prime q) (cols : Γ ⊢[PRAAx] onColumns q k A B r m) :
    Γ ⊢[PRAAx] modAt q k A B r m := by
  unfold modAt bound boundRow
  ipra_enter [hi,hj] with [hq,cols] using [subst_prime,subst_onColumns,subst_matSub,
    subst_cell,subst_atLeast]
  have col := column_at cols hj
  refine floor_of_equal _ _ _ _ hq ?_ (cell_bound col hi (le_refl one))
  have entry := fun (X : PTm (n+2)) =>
    rationalEq_trans (matEq_at (matMul_stdCol X _ _ _ hj) hi (le_refl one))
      (rationalEq_of_eq (colOfMat_at _ _ _ _ hi))
  refine rationalEq_trans (rationalEq_of_eq (matSub_at _ _ _ _ _ _ hi hj)) ?_
  exact rationalEq_trans (rationalEq_subtract_congr (rationalEq_symm (entry _))
    (rationalEq_symm (entry _))) (rationalEq_of_eq
      (matSub_at _ _ _ _ _ _ hi (le_refl one)).eqSymm)

#print axioms subst_onColumns
#print axioms column_at
#print axioms of_columns

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
