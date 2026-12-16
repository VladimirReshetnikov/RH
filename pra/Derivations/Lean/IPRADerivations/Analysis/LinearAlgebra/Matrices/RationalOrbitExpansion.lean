import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFamilyGram
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalFiniteFubini

/-! # Hilbert–Schmidt pairing of two finite sums of operators

Expand each side using additivity. The resulting double sum uses
the entries of the cross Gram matrix. Both index ranges may be empty. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open RationalMatrixAlgebra
open RationalBlockTriangular (zeroMat matMul_zero_left matMul_zero_right transpose_zeroMat)
open RationalMetricTraceInequalities (hsInner hsNormSq subst_hsInner hsInner_congr_matEq
  hsInner_add_left hsInner_add_right rectMetricAdjoint)
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq matTrace_zero)
open RationalAlgebra (add_congr)
open RationalGreedySubspaceSelection (matSum matSum_zero matSum_succ subst_matSum)
open RationalFiniteSum (subst_sum)
open RationalFiniteFubini (row rowFirst row_sum_at)
open GaussianRationalFubini (row_entry)
open private sum_zero_eq_scalarZero from
  IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse

variable {n : ℕ} {Γ : List (Fm PTm n)}

def crossData (G H m x y : PTm n) := pairT (pairT G H) (pairT (pairT x y) m)

ipra_subst crossData

theorem cross_body_at (X Y : PTm 2) (G H m x y i j : PTm n) :
    Γ ⊢[PRAAx] inst3 (crossBody X Y) i j (crossData G H m x y) ≐
      hsInner G H (inst2 X i x) (inst2 Y j y) m m := by
  change Γ ⊢[PRAAx] Syn.subst ![i,j,crossData G H m x y] (crossBody X Y) ≐ _
  simp only [crossBody,subst_hsInner,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  ipra_pair_simp using [crossData,subst_hsInner,subst_inst2]

theorem inner_row (X Y : PTm 2) (G H m i M x y : PTm n) :
    Γ ⊢[PRAAx] hsInner G H (inst2 X i x) (matSum Y M y m) m m ≐
      row (crossBody X Y) i M (crossData G H m x y) := by
  unfold row
  ipra_induct M using [subst_hsInner,subst_inst2,subst_matSum,subst_sum,subst_crossData]
  · refine (hsInner_congr_matEq (matEq_refl _ _ _) (matSum_zero _ _ _)).eqTrans ?_
    exact (matTrace_congr_matEq (matMul_zero_right _ _ _ _)).eqTrans
      ((matTrace_zero _).eqTrans (sum_zero_eq_scalarZero _ _).eqSymm)
  · ipra_step [ih] using [subst_hsInner,subst_inst2,subst_matSum,subst_sum,subst_crossData]
    refine (hsInner_congr_matEq (matEq_refl _ _ _) (matSum_succ _ _ _ _)).eqTrans ?_
    refine (hsInner_add_right _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (RationalFiniteSum.sum_succ _ _ _).eqSymm)
    refine add_congr ih ?_
    refine Prf.eqTrans ?_ (row_entry _ _ _ _).eqSymm
    exact (cross_body_at X Y _ _ _ _ _ _ _).eqSymm

private theorem adjoint_zero (G H m : PTm n) :
    Γ ⊢[PRAAx] matEq (rectMetricAdjoint G H (zeroMat m m) m m) (zeroMat m m) m m := by
  refine matEq_trans (matMul_congr_left G m m m ?_) (matMul_zero_left m m m G)
  exact matEq_trans (matMul_congr_right _ m m m (transpose_zeroMat m m))
    (matMul_zero_right _ _ _ _)

theorem inner_sums (X Y : PTm 2) (G H m N M x y : PTm n) :
    Γ ⊢[PRAAx] hsInner G H (matSum X N x m) (matSum Y M y m) m m ≐
      rowFirst (crossBody X Y) N M (crossData G H m x y) := by
  unfold rowFirst
  ipra_induct N using [subst_hsInner,subst_matSum,subst_sum,subst_crossData]
  · refine (hsInner_congr_matEq (matSum_zero _ _ _) (matEq_refl _ _ _)).eqTrans ?_
    refine (matTrace_congr_matEq (matEq_trans (matMul_congr_left _ _ _ _ (adjoint_zero _ _ _))
      (matMul_zero_left _ _ _ _))).eqTrans ?_
    exact (matTrace_zero _).eqTrans (sum_zero_eq_scalarZero _ _).eqSymm
  · ipra_step [ih] using [subst_hsInner,subst_matSum,subst_sum,subst_crossData]
    refine (hsInner_congr_matEq (matSum_succ _ _ _ _) (matEq_refl _ _ _)).eqTrans ?_
    refine (hsInner_add_left _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (RationalFiniteSum.sum_succ _ _ _).eqSymm)
    refine add_congr ih ?_
    refine Prf.eqTrans ?_ (row_sum_at _ _ _ _).eqSymm
    exact inner_row X Y _ _ _ _ _ _ _

theorem norm_sum (F : PTm 2) (G H m N x : PTm n) :
    Γ ⊢[PRAAx] hsNormSq G H (matSum F N x m) m m ≐
      rowFirst (crossBody F F) N N (crossData G H m x x) :=
  inner_sums F F G H m N N x x

#print axioms inner_sums
#print axioms norm_sum

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
