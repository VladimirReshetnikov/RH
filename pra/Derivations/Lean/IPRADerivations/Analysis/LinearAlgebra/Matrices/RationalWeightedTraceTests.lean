import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTraceFit
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAverageComparison

/-! # Extending trace tests by linearity

Agreement against each matrix in a list implies agreement against
any linear combination, including a computed Gram projection. -/

set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalOperatorColumns

open_ipra
open RationalAlgebra (add_congr multiply_congr)
open RationalArithmetic (add multiply)
open RationalBlockTriangular (matMul_zero_right)
open RationalGreedySubspaceSelection (matSum_zero)
open RationalMatrixAlgebra
open RationalMatrixAverages (test_succ test weighted weighted_at subst_weighted)
open RationalMatrixFamilies (project)
open RationalMatrixScaling (scaleMat_mul_left)
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_congr_matEq matTrace_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {N m x X Y : PTm n}

theorem weighted_step (c F : PTm 2) (X m i w x : PTm n) :
    Γ ⊢[PRAAx] matTrace (matMul X (weighted c F (succ i) w x m) m m m) m ≐
      add (matTrace (matMul X (weighted c F i w x m) m m m) m)
        (multiply (inst2 c i w) (matTrace (matMul X (inst2 F i x) m m m) m)) := by
  refine (test_succ (RationalMatrixAverages.weightedBody c F) X i (RationalMatrixAverages.data w x m) m).eqTrans (add_congr (.eqRefl _) ?_)
  unfold test
  ipra_rw [weighted_at] using [subst_matTrace,subst_matMul]
  exact (matTrace_congr_matEq (scaleMat_mul_left _ _ _ _ _ _)).eqTrans (matTrace_scale _ _ _)

theorem weighted_agreement (c : PTm 2) (w : PTm n) (h : Γ ⊢[PRAAx] traceAgreement F X Y m N x) :
    Γ ⊢[PRAAx] matTrace (matMul X (weighted c F N w x m) m m m) m ≐
      matTrace (matMul Y (weighted c F N w x m) m m m) m := by
  ipra_binduct_upto N using [subst_matTrace,subst_matMul,subst_weighted]
  · have z (A : PTm n) := matTrace_congr_matEq
      (matEq_trans (matMul_congr_right (Γ := Γ) A m m m (matSum_zero
        (RationalMatrixAverages.weightedBody c F) (RationalMatrixAverages.data w x m) m))
        (matMul_zero_right _ _ _ _))
    exact (z X).eqTrans (z Y).eqSymm
  · ipra_step [ih,hi] with [h] using [subst_matTrace,subst_matMul,subst_weighted,subst_traceAgreement]
    exact (weighted_step c F _ _ _ _ _).eqTrans
      ((add_congr ih (multiply_congr (.eqRefl _) (traceAgreement_at h hi))).eqTrans
        (weighted_step c F _ _ _ _ _).eqSymm)

theorem project_agreement (G A : PTm n) (h : Γ ⊢[PRAAx] traceAgreement F X Y m N x) :
    Γ ⊢[PRAAx] matTrace (matMul X (project F G A m N x) m m m) m ≐
      matTrace (matMul Y (project F G A m N x) m m m) m :=
  weighted_agreement _ _ h

#print axioms weighted_step
#print axioms weighted_agreement
#print axioms project_agreement

end LeanProofs.IPRA.Analysis.RationalOperatorColumns
