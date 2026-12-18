import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCompanionMatrix
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDeterminantIteration

/-! # Agreement of two rational matrix power programs

The determinant iteration multiplies on the right. The cyclic
action multiplies on the left. Both give the same square matrix.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalArgmin (subst_rationalEq)
open RationalArithmetic (select_one select_zero)
open RationalCompanionMatrix (unit subst_unit unit_lookup)
open RationalDeterminantIteration (iterate subst_iterate start advance)
open RationalDivision (rationalEq_of_eq)
open RationalGaussianEmbedding (scalarOne subst_scalarOne embed_eq_iff)
open RationalMatrixAlgebra
open RationalSquareComposition (same lift read subst_lift subst_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unit_identity (m : PTm n) : Γ ⊢[PRAAx] matEq (unit m) (identityMat m) m m := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] using [subst_identityMat,subst_unit,subst_rationalEq,
    GaussianPolynomialDeterminantTerms.subst_cell]
  ipra_scope [i,j] sh Δ shifting [m]
  apply rationalEq_of_eq
  refine (unit_lookup _ _ _ hi hj).eqTrans ?_
  ipra_by_cases eq : i ≐ j with *
  · exact (select_one _ _ _ (eqb_of_eq eq)).eqTrans (identityMat_diag _ _ _ hi hj eq).eqSymm
  · exact (select_zero _ _ _ (eqb_of_ne eq)).eqTrans (identityMat_off _ _ _ hi hj eq).eqSymm

theorem matEq_of_lift {A B m : PTm n}
    (h : Γ ⊢[PRAAx] same (lift A m) (lift B m) m) :
    Γ ⊢[PRAAx] matEq A B m m := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [h] using [subst_same,subst_lift,subst_rationalEq,
    GaussianPolynomialDeterminantTerms.subst_cell]
  exact (embed_eq_iff _ _).iffMp (read h hi hj)

theorem iterate_power (A m i : PTm n) :
    Γ ⊢[PRAAx] matEq (iterate A m scalarOne i) (power A m i) m m := by
  ipra_binduct i using [subst_power,subst_iterate,subst_matEq,subst_scalarOne]
  · ipra_rw [start,power_zero] using [subst_matEq]
    exact unit_identity _
  · ipra_step [ih] using [subst_power,subst_iterate,subst_matEq,subst_scalarOne]
    ipra_rw [advance,power_succ] using [subst_matEq]
    refine matEq_trans (matEq_symm (matEq_matMul_product _ _ _)) ?_
    refine matEq_trans (matMul_congr_left _ _ _ _ ih) ?_
    exact matEq_symm (commute_power _ (matEq_refl _ _ _))

#print axioms unit_identity
#print axioms matEq_of_lift
#print axioms iterate_power

end LeanProofs.IPRA.Analysis.RationalCyclicAction
