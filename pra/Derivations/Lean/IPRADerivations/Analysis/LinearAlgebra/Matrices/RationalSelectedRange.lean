import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedTrace

/-! # The range selected by column absorption

Every endomorphism fixing the original columns fixes their selected
projector. Thus any retraction onto this range has trace equal to
the rank computed by the selection algorithm. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalSyntheticBounds (natCode)
open RationalMatrixAlgebra
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm)
open RationalSelectedColumns (selected_at)
open RationalMatrixTraceAndProjectors (metricProjector matTrace matTrace_mul_cyclic matTrace_congr_matEq)
open RationalOrthogonalBasis (absorbBasis absorbIdxMatch subst_absorbIdxMatch colVec colVec_at
  subst_colVec colVec_congr_matEq)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem fixes_column {E W m k j : PTm n}
    (fix : Γ ⊢[PRAAx] matEq (matMul E W m m k) W m k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] matEq (matMul E (colVec W m j) m m one) (colVec W m j) m one :=
  matEq_trans (column_mul E W m m k j hj) (colVec_congr_matEq fix hj)

theorem fixes_pivot {E W V m k idx r j : PTm n}
    (fix : Γ ⊢[PRAAx] matEq (matMul E W m m k) W m k)
    (sel : Γ ⊢[PRAAx] absorbIdxMatch V W m zero idx r k) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] matEq (colVec (matMul E V m m r) m j) (colVec V m j) m one := by
  have pick := selected_at sel hj
  have col := pick.andE₂
  ipra_rw [zero_add j] at col using [subst_matEq,subst_colVec]
  refine matEq_trans (matEq_symm (column_mul E V m m r j hj)) ?_
  exact matEq_trans (matMul_congr_right E m m one col)
    (matEq_trans (fixes_column fix pick.andE₁) (matEq_symm col))

theorem fixes_pivots {E W V m k idx r : PTm n}
    (fix : Γ ⊢[PRAAx] matEq (matMul E W m m k) W m k)
    (sel : Γ ⊢[PRAAx] absorbIdxMatch V W m zero idx r k) :
    Γ ⊢[PRAAx] matEq (matMul E V m m r) V m r := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [fix,sel] using
    [subst_matEq,subst_matMul,subst_absorbIdxMatch,subst_rationalEq,subst_cell]
  ipra_scope [i,j] sh Δ shifting [E,V,m,r]
  have eq := matEq_at (fixes_pivot fix sel hj) hi (show Δ ⊢[PRAAx] lt zero one from le_refl one)
  exact rationalEq_trans (rationalEq_of_eq (colVec_at (matMul E' V' m' m' r') m' j i hi).eqSymm)
    (rationalEq_trans eq (rationalEq_of_eq (colVec_at V' m' j i hi)))

theorem fixes_right_mul {E W m k : PTm n} (X r : PTm n)
    (fix : Γ ⊢[PRAAx] matEq (matMul E W m m k) W m k) :
    Γ ⊢[PRAAx] matEq (matMul E (matMul W X m k r) m m r) (matMul W X m k r) m r :=
  matEq_trans (matEq_symm (matMul_assoc E W X m m k r)) (matMul_congr_left X m k r fix)

theorem fixes_selected (G E W m k : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (fix : Γ ⊢[PRAAx] matEq (matMul E W m m k) W m k) :
    let Q := selectedProjector G W m k
    Γ ⊢[PRAAx] matEq (matMul E Q m m m) Q m m := by
  let r := selectedRank G W m k
  have sel := select_prefix G W m k r sym piv (le_refl r)
  have first := fixes_pivots fix sel.andE₂
  exact fixes_product G (fixes_right_mul _ m (fixes_right_mul _ r first))

theorem trace_of_retraction (G W B m k : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (fix : Γ ⊢[PRAAx] matEq (matMul (matMul W B m k m) W m m k) W m k) :
    Γ ⊢[PRAAx] matTrace (matMul W B m k m) m ≐ natCode (selectedRank G W m k) := by
  let E := matMul W B m k m
  let Q := selectedProjector G W m k
  have sel := selected_projector G W m k sym piv
  have left := fixes_product B sel.andE₂.andE₂
  have right := fixes_selected G E W m k sym piv fix
  exact (matTrace_congr_matEq left).eqSymm.eqTrans ((matTrace_mul_cyclic Q E m m).eqTrans
    ((matTrace_congr_matEq right).eqTrans sel.andE₂.andE₁))

#print axioms fixes_selected
#print axioms trace_of_retraction

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
