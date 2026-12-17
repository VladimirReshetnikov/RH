import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCayley
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSumTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedMatrixSum

/-! # Finite families closed under taking adjoints

If a permutation pairs each operator with its adjoint, their sum is
self-adjoint. The pairing uses only equality of matrices after applying
the given form, so the form need not be invertible. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10500

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalArgmin (rationalEq)
open RationalBlockTriangular (matAdd_congr_matEq transpose_zeroMat)
open RationalCayley (adjoints)
open RationalFiniteSum (termwiseEq)
open RationalGreedySubspaceSelection (matSum subst_matSum matSum_zero matSum_succ)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq scaleMat_mul_right scaleMat_mul_left)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (transpose_matAdd transpose_scaleMat)
open RationalMetricTraceInequalities (selfAdjoint)
open RationalPermutationSum (permutes)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {F p q : PTm 2} {x G m z N : PTm n}

namespace RationalCayley

ipra_subst adjoints [subst_matEq,subst_matMul,subst_transpose]

theorem scale_adjoints {A B a b : PTm n} (e : Γ ⊢[PRAAx] rationalEq a b)
    (h : Γ ⊢[PRAAx] adjoints G A B m) :
    Γ ⊢[PRAAx] adjoints G (scaleMat a A m m) (scaleMat b B m m) m := by
  refine matEq_trans (matMul_congr_left G m m m (transpose_scaleMat _ _ _ _)) ?_
  exact matEq_trans (scaleMat_mul_right _ _ _ _ _ _)
    (matEq_trans (scaleMat_congr_matEq e h) (matEq_symm (scaleMat_mul_left _ _ _ _ _ _)))

end RationalCayley

namespace RationalMatrixFamilies

def transposeBody (F : PTm 2) : PTm 2 :=
  let m := sndT (var 1)
  transpose (inst2 F (var 0) (fstT (var 1))) m m

theorem transposeBody_at (F : PTm 2) (i x m : PTm n) :
    Γ ⊢[PRAAx] inst2 (transposeBody F) i (pairT x m) ≐ transpose (inst2 F i x) m m := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT x m] (transposeBody F) ≐ _
  simp only [transposeBody,subst_transpose,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_transpose,subst_inst2]

theorem transpose_sum (F : PTm 2) (N x m : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (matSum F N x m) m m)
      (matSum (transposeBody F) N (pairT x m) m) m m := by
  ipra_binduct N using [subst_matEq,subst_transpose,subst_matSum]
  · exact matEq_trans (transpose_congr_matEq (matSum_zero _ _ _))
      (matEq_trans (transpose_zeroMat _ _) (matEq_symm (matSum_zero _ _ _)))
  · ipra_step [ih] using [subst_matEq,subst_transpose,subst_matSum]
    refine matEq_trans (transpose_congr_matEq (matSum_succ _ _ _ _)) ?_
    refine matEq_trans (transpose_matAdd _ _ _ _) ?_
    exact matEq_trans (matAdd_congr_matEq ih (matEq_of_eq (transposeBody_at _ _ _ _).eqSymm))
      (matEq_symm (matSum_succ _ _ _ _))

theorem selfAdjoint_sum (perm : Γ ⊢[PRAAx] permutes p q N z)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      adjoints (Syn.shift G) (inst2 F (var 0) (Syn.shift x))
        (inst2 F (inst2 p (var 0) (Syn.shift z)) (Syn.shift x)) (Syn.shift m))) :
    Γ ⊢[PRAAx] selfAdjoint G (matSum F N x m) m := by
  refine matEq_symm (matEq_trans (matMul_congr_left G m m m (transpose_sum _ _ _ _))
    (sum_transport perm ?_))
  unfold permutedFactors
  ipra_enter [hi] using [subst_matEq,subst_matMul,subst_inst2]
  ipra_rw [transposeBody_at] using [subst_matEq,subst_matMul]
  exact h.allOpen.wk.impE hi

#print axioms selfAdjoint_sum

end RationalMatrixFamilies

namespace RationalMatrixAverages

theorem weighted_ext (F : PTm 2) (x m : PTm n) {c d : PTm 2} {w : PTm n}
    (h : Γ ⊢[PRAAx] termwiseEq c d N w z) :
    Γ ⊢[PRAAx] matEq (weighted c F N w x m) (weighted d F N z x m) m m := by
  unfold weighted
  ipra_binduct_upto N using [subst_matEq,subst_matSum,subst_data]
  · exact matEq_trans (matSum_zero _ _ _) (matEq_symm (matSum_zero _ _ _))
  · ipra_step [ih,hi] using [subst_matEq,subst_matSum,subst_data]
    refine matEq_trans (matSum_succ _ _ _ _) (matEq_trans (matAdd_congr_matEq ih ?_)
      (matEq_symm (matSum_succ _ _ _ _)))
    ipra_rw [weighted_at c F _ _ _ _,weighted_at d F _ _ _ _] using [subst_matEq]
    exact scaleMat_congr_matEq (h.allOpen.wk.wk.impE hi) (matEq_refl _ _ _)

#print axioms weighted_ext

end RationalMatrixAverages

end LeanProofs.IPRA.Analysis
