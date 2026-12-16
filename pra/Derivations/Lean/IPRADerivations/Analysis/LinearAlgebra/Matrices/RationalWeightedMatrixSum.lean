import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSplitCompression

/-! # Finite linear combinations of square matrices and their traces -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra

open RationalMatrixAlgebra
open RationalBlockTriangular (matAdd_congr_matEq matMul_zero_left matMul_zero_right)
open RationalLocalExceptional (matMul_add_left matMul_add_right)
open RationalLocalInversion (scaleMat_congr_matEq scaleMat_mul_left scaleMat_mul_right)
open RationalDivision (reciprocal rationalEq_refl)
open GaussianRationalSyntheticBounds (natCode)
open RationalGreedySubspaceSelection (matAvg matSum matSum_zero matSum_succ subst_matSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalBlockTriangular (matAdd matAdd_comm matAdd_assoc matAdd_zero_left subst_matAdd)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matAdd_sub_cancel matTrace matTrace_scale
  matTrace_add matTrace_congr_matEq matTrace_zero subst_matTrace)
open RationalLocalExceptional (scaleMat_add)
open RationalArithmetic (multiply subst_multiply)

def data (w x m : PTm n) := pairT w (pairT x m)

ipra_subst data

def weightedBody (c F : PTm 2) : PTm 2 :=
  let m := sndT (sndT (var 1))
  scaleMat (inst2 c (var 0) (fstT (var 1))) (inst2 F (var 0) (fstT (sndT (var 1)))) m m

def weighted (c F : PTm 2) (N w x m : PTm n) :=
  matSum (weightedBody c F) N (data w x m) m

ipra_subst weighted [subst_matSum,subst_data]

theorem weighted_at (c F : PTm 2) (w x m i : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedBody c F) i (data w x m) ≐
      scaleMat (inst2 c i w) (inst2 F i x) m m := by
  change Γ ⊢[PRAAx] Syn.subst ![i,data w x m] (weightedBody c F) ≐ _
  simp only [weightedBody,subst_scaleMat,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [data,subst_scaleMat,subst_inst2]

def traceBody (c F : PTm 2) : PTm 2 :=
  multiply (inst2 c (var 0) (fstT (var 1)))
    (matTrace (inst2 F (var 0) (fstT (sndT (var 1)))) (sndT (sndT (var 1))))

theorem trace_at (c F : PTm 2) (w x m i : PTm n) :
    Γ ⊢[PRAAx] inst2 (traceBody c F) i (data w x m) ≐
      multiply (inst2 c i w) (matTrace (inst2 F i x) m) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,data w x m] (traceBody c F) ≐ _
  simp only [traceBody,subst_multiply,subst_matTrace,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [data,subst_multiply,subst_matTrace,subst_inst2]

open RationalFiniteSum (subst_sum)
open RationalAlgebra (add_congr)
open private scalarZero_eq_integerCode_zero from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection

def weightedTrace (c F : PTm 2) (N w x m : PTm n) :=
  RationalFiniteSum.sum (traceBody c F) N (data w x m)

ipra_subst weightedTrace [subst_sum,subst_data]

theorem weighted_trace (c F : PTm 2) (N w x m : PTm n) :
    Γ ⊢[PRAAx] matTrace (weighted c F N w x m) m ≐ weightedTrace c F N w x m := by
  unfold weighted weightedTrace
  ipra_induct N using [subst_matTrace,subst_matSum,subst_sum,subst_data]
  · refine (matTrace_congr_matEq (matSum_zero _ _ _)).eqTrans ?_
    exact ((matTrace_zero _).eqTrans scalarZero_eq_integerCode_zero).eqTrans
      (RationalFiniteSum.sum_zero _ _).eqSymm
  · ipra_step [ih] using [subst_matTrace,subst_matSum,subst_sum,subst_data]
    refine (matTrace_congr_matEq (matSum_succ _ _ _ _)).eqTrans ?_
    refine (matTrace_add _ _ _).eqTrans ?_
    refine Prf.eqTrans ?_ (RationalFiniteSum.sum_succ _ _ _).eqSymm
    refine add_congr ih ?_
    refine Prf.eqTrans ?_ (trace_at c F _ _ _ _).eqSymm
    refine Prf.eqTrans ?_ (matTrace_scale _ _ _)
    ipra_rw [weighted_at c F _ _ _ _] using [subst_matTrace]

#print axioms weighted_trace

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
