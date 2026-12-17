import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitFactor
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceRamifiedFactor
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceIntegralFrame

/-! # Congruent columns in a cyclic basis -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalCyclicAction (power subst_power orbit_integral diff_apply subst_difference)
open RationalDivision (rationalEq_of_eq)
open RationalLocalDefect (integralRect_subMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matMul_sub_left
  matMul_sub_right)
open RationalMatrixValuation
open RationalPrimeSumFloor (subst_atLeast)
open RationalRowSampling (ones subst_ones)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol matMul_stdCol colOfMat_at subst_colOfMat)
open private ones_at from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOnesSquare
open private lt_one_eq_zero from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

variable {n : ℕ} {Γ : List (Fm PTm n)} {p U S h i j : PTm n}

def cyclicColumns (U h : PTm n) :=
  let m := Syn.shift h
  Fm.all (lt (var 0) m ⟶ matEq (matMul (power (Syn.shift U) m (var 0))
    (stdCol m zero) m m one) (stdCol m (var 0)) m one)

ipra_subst cyclicColumns [subst_matEq,subst_matMul,subst_power,subst_stdCol,
  RationalMatrixAlgebra.subst_up_shift]

theorem cyclic_at (cols : Γ ⊢[PRAAx] cyclicColumns U h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] matEq (matMul (power U h j) (stdCol h zero) h h one) (stdCol h j) h one := by
  ipra_elim cols at j with [hj] using [cyclicColumns,subst_matEq,subst_matMul,subst_power,subst_stdCol]

theorem ones_column (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] matEq (matMul (ones h) (stdCol h j) one h one) (identityMat one) one one := by
  refine matEq_trans (matMul_stdCol _ _ _ _ hj) ?_
  unfold matEq matEqRow
  ipra_enter [hr,hc] with [hj] using [subst_cell,subst_colOfMat,subst_identityMat,subst_rationalEq,
    subst_ones]
  ipra_rw [lt_one_eq_zero hr,lt_one_eq_zero hc] using [subst_rationalEq,subst_cell]
  exact rationalEq_of_eq ((colOfMat_at _ _ _ _ (le_refl one)).eqTrans
    ((ones_at (le_refl one) hj).eqTrans
      (identityMat_diag _ _ _ (le_refl one) (le_refl one) (.eqRefl _)).eqSymm))

def collapse (h : PTm n) := matMul (stdCol h zero) (ones h) h one h

ipra_subst collapse [subst_matMul,subst_ones,subst_stdCol]

theorem collapse_at (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] matEq (matMul (collapse h) (stdCol h j) h h one) (stdCol h zero) h one :=
  matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matEq_trans
    (matMul_congr_right _ _ _ _ (ones_column hj)) (matMul_id_right _ _ _))

theorem column_identity (S : PTm n) (cols : Γ ⊢[PRAAx] cyclicColumns U h)
    (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] matEq
      (matMul (matSub (matMul S (collapse h) h h h) S h h) (stdCol h j) h h one)
      (matMul S (matMul (RationalCyclicAction.difference (power U h j) h) (stdCol h zero) h h one)
        h h one) h one := by
  refine matEq_trans (matMul_sub_left _ _ _ _ _ _) ?_
  refine matEq_trans (matSub_congr_matEq (matEq_trans (matMul_assoc _ _ _ _ _ _ _)
    (matMul_congr_right _ _ _ _ (collapse_at hj))) (matEq_refl _ _ _)) ?_
  exact matEq_trans (matEq_symm (matMul_sub_right _ _ _ _ _ _)) (matMul_congr_right _ _ _ _
    (matEq_symm (matEq_trans (diff_apply _ _ _ _) (matSub_congr_matEq (matEq_refl _ _ _)
      (cyclic_at cols hj)))))

#print axioms collapse_at
#print axioms column_identity

end LeanProofs.IPRA.Analysis.RationalMetricGraph
