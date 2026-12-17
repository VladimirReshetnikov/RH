import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTraceProjection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedMatrixSum
import IPRADerivations.Core.InductTactics

/-! # Trace expansions from constant translated diagonals

The translations acting on the target can differ from the translations
used to compute the character. If every diagonal entry of Dᵢ M equals
the coefficient cᵢ, its trace equals the dimension times cᵢ. Thus one
common factor converts the weighted operator into a trace expansion. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalAlgebra (multiply_commutative)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply recode subst_recode recode_guard)
open RationalBlockTriangular (matAdd_congr_matEq matMul_zero_right)
open RationalDivision (multiply_rationalEq_congr rationalEq_of_eq rationalEq_refl rationalEq_recode
  rationalEq_symm rationalEq_trans)
open RationalFiniteSum (sum_ext term termwiseEq)
open RationalGreedySubspaceSelection (matSum_zero matSum_succ)
open RationalIntegralProjection (traceWeights traceWeights_at subst_traceWeights)
open RationalLocalClearing (weightedSum subst_weightedSum weightedSum_zero weightedSum_succ)
open RationalLocalExceptional (scaleMat_add)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_eq_mul_left
  scaleMat_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixAverages (weighted subst_weighted weighted_at)
open RationalMatrixTraceAndProjectors (matTrace diagSumBody inst2_diagSumBody matTrace_mul_cyclic)
open RationalNaturalScaling (divide_scale)
open RationalSumConstants (sum_constant constantBody term_constant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {U D c : PTm 2} {P M s m k N w y x v : PTm n}

namespace RationalMatrixTraceAndProjectors

def constantDiagonal (M k s : PTm n) := Fm.all (lt (var 0) (Syn.shift k) ⟶
  rationalEq (cell (Syn.shift M) (var 0) (var 0)) (Syn.shift s))

ipra_subst constantDiagonal [Syn.shift_subst,Syn.subst_shift,subst_rationalEq,subst_cell]

theorem trace_constant (h : Γ ⊢[PRAAx] constantDiagonal M k s) :
    Γ ⊢[PRAAx] matTrace M k ≐ multiply (natCode k) s := by
  refine (sum_ext diagSumBody constantBody k M (recode s) ?_).eqTrans ?_
  · unfold termwiseEq
    ipra_enter [hi] using [subst_recode]
    rw [term,inst2_diagSumBody,term_constant]
    exact rationalEq_trans (h.allOpen.wk.impE hi) (rationalEq_symm (rationalEq_recode _))
  · exact (sum_constant _ _ (recode_guard _)).eqTrans ((multiply_commutative _ _).eqTrans
      (multiply_rationalEq_congr (rationalEq_refl _) (rationalEq_recode _)))

end RationalMatrixTraceAndProjectors

namespace RationalLocalClearing

/-- Translate a list of scaled coefficients into a scalar times a weighted sum. -/
theorem weightedSum_scaled (U : PTm 2) (m y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      rationalEq (entry (Syn.shift v) (var 0))
        (multiply (Syn.shift s) (inst2 c (var 0) (Syn.shift w))))) :
    Γ ⊢[PRAAx] matEq (weightedSum U v m N y)
      (scaleMat s (weighted c U N w y m) m m) m m := by
  ipra_binduct_upto N using [subst_matEq,subst_weightedSum,subst_scaleMat,subst_weighted]
  · refine matEq_trans (weightedSum_zero _ _ _ _) (matEq_symm ?_)
    exact matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) (matSum_zero _ _ _))
      (matEq_trans (scaleMat_eq_mul_left _ _ _ _) (matMul_zero_right _ _ _ _))
  · ipra_step [ih,hi] using [subst_matEq,subst_scaleMat,subst_weighted,subst_weightedSum]
    refine matEq_trans (weightedSum_succ _ _ _ _ _) (matEq_symm ?_)
    refine matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) (matSum_succ _ _ _ _)) ?_
    refine matEq_trans (scaleMat_add _ _ _ _ _) (matAdd_congr_matEq (matEq_symm ih) ?_)
    exact matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) (matEq_of_eq (weighted_at _ _ _ _ _ _)))
      (matEq_trans (scaleMat_scaleMat _ _ _ _ _)
        (scaleMat_congr_matEq (rationalEq_symm (h.allOpen.wk.wk.impE hi)) (matEq_refl _ _ _)))

end RationalLocalClearing

namespace RationalCyclicAction

open RationalMatrixTraceAndProjectors (constantDiagonal subst_constantDiagonal trace_constant)

def translatedDiagonals (D c : PTm 2) (M k N x w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    constantDiagonal (matMul (inst2 D (var 0) (Syn.shift x)) (Syn.shift M)
      (Syn.shift k) (Syn.shift k) (Syn.shift k)) (Syn.shift k) (inst2 c (var 0) (Syn.shift w)))

ipra_subst translatedDiagonals [Syn.shift_subst,Syn.subst_shift,subst_constantDiagonal,
  subst_matMul,subst_inst2]

theorem trace_expansion_of_diagonal (hk : Γ ⊢[PRAAx] le one k)
    (h : Γ ⊢[PRAAx] translatedDiagonals D c M k N x w)
    (eq : Γ ⊢[PRAAx] matEq P (weighted c U N w y m) m m) :
    Γ ⊢[PRAAx] traceExpansion U D P M (natCode k) m k N y x := by
  refine matEq_trans eq (matEq_symm (matEq_trans
    (scaleMat_congr_matEq (rationalEq_refl _) (RationalLocalClearing.weightedSum_scaled U m y ?_))
    (divide_scale _ _ _ _ hk)))
  ipra_enter [hi] using [subst_traceWeights,subst_natCode]
  exact rationalEq_of_eq ((traceWeights_at _ _ _ _ hi).eqTrans
    ((matTrace_mul_cyclic _ _ _ _).eqTrans (trace_constant (h.allOpen.wk.impE hi))))

#print axioms trace_expansion_of_diagonal

end RationalCyclicAction

end LeanProofs.IPRA.Analysis
