import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalActionScale
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalConvolution
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixReindex
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitSecondMoment
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedMatrixSum

/-! # Products of weighted sums of a finite matrix action

At step i, reindex the entire second factor by left multiplication
by i. The new coefficient at g is c(i) d(i⁻¹g). Summing these
increments gives the convolution without requiring the enumeration
of the matrices to be injective. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra
open GaussianRationalPermutationSum (inverse_at)
open RationalActionScale (scale_product)
open RationalAlgebra (add_congr)
open RationalArithmetic (add multiply subst_add subst_multiply)
open RationalBlockTriangular (matAdd matAdd_congr_matEq matAdd_zero_left matMul_zero_left subst_matAdd
  zeroMat subst_zeroMat)
open RationalDivision (rationalEq_refl)
open RationalGreedySubspaceSelection (matSum_zero matSum_succ)
open RationalLocalExceptional (matMul_add_left)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixFamilies (sum_left corresponds)
open RationalNaturalScaling (scale_zero scalar_add)
open RationalProjectedEnergy (leftAction leftAt action_at subst_leftAction subst_leftAt)
open RationalProjectedEnergy.Regular (convolution convolutionData convolution_at convolutionTerm
  convolutionTerm_at subst_convolutionData)
open private natCode_zero_eq_scalarZero scalarZero_eq_integerCode_zero from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {U p q : PTm 2} {N m x u i : PTm n}

theorem weighted_add (c d h U : PTm 2) (N z w y x m : PTm n)
    (coeff : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 h (var 0) (Syn.shift y) ≐
        add (inst2 c (var 0) (Syn.shift z)) (inst2 d (var 0) (Syn.shift w)))) :
    Γ ⊢[PRAAx] matEq (weighted h U N y x m)
      (matAdd (weighted c U N z x m) (weighted d U N w x m) m m) m m := by
  have e : Γ ⊢[PRAAx] splitFactors (weightedBody h U) (weightedBody c U) (weightedBody d U)
      (identityMat m) (identityMat m) m m N (data y x m) (data z x m) (data w x m) := by
    unfold splitFactors
    ipra_enter [hj] using [subst_matEq,subst_matMul,subst_identityMat,subst_matAdd,subst_inst2,subst_data]
    have a := coeff.allOpen.wk.impE hj
    ipra_rw [weighted_at h U _ _ _ _,weighted_at c U _ _ _ _,weighted_at d U _ _ _ _,a]
      using [subst_matEq,subst_matMul,subst_matAdd,subst_scaleMat]
    exact matEq_trans (matMul_id_right _ _ _)
      (matEq_trans (matMul_id_left _ _ _) (matEq_symm (scalar_add _ _ _ _ _)))
  exact matEq_trans (matEq_symm (matEq_trans (matMul_id_right _ _ _) (matMul_id_left _ _ _)))
    ((split_sum e N).impE (le_refl _))

private def row (q c d : PTm 2) : PTm 2 :=
  let iu := fstT (var 1)
  let zw := sndT (var 1)
  inst2 (convolutionTerm q c d) (fstT iu) (pairT (var 0) (pairT (sndT iu) zw))

private theorem row_at (q c d : PTm 2) (g i u z w : PTm n) :
    Γ ⊢[PRAAx] inst2 (row q c d) g (convolutionData i u z w) ≐
      inst2 (convolutionTerm q c d) i (pairT g (pairT u (pairT z w))) := by
  change Γ ⊢[PRAAx] Syn.subst ![g,convolutionData i u z w] (row q c d) ≐ _
  simp only [row,subst_inst2,subst_pairT,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [convolutionData,subst_inst2,subst_pairT]

private theorem product_row (c d : PTm 2) (z w : PTm n)
    (act : Γ ⊢[PRAAx] leftAt U p q N m x u i) :
    Γ ⊢[PRAAx] matEq
      (matMul (scaleMat (inst2 c i z) (inst2 U i x) m m) (weighted d U N w x m) m m m)
      (weighted (row q c d) U N (convolutionData i u z w) x m) m m := by
  apply matEq_symm
  apply sum_left act.andE₁
  unfold corresponds
  have perm := act.andE₁
  ipra_enter [hj] with [perm] using [RationalPermutationSum.subst_permutes,subst_matEq,subst_matMul,subst_scaleMat,
    subst_inst2,subst_pairT,subst_data,subst_convolutionData]
  ipra_scope j sh Δ shifting [i,u,z,w,x,m]
  have inverse := inverse_at p q _ _ _ perm.andE₂.andE₂.andE₁ hj
  have e := (row_at (Γ := Δ) q c d (inst2 p j (pairT i' u')) i' u' z' w').eqTrans
    ((convolutionTerm_at _ _ _ _ _ _ _ _).eqTrans
      (RationalAlgebra.multiply_congr (.eqRefl _) (congrInst2 d inverse (.eqRefl _))))
  ipra_rw [weighted_at (row q c d) U (convolutionData i' u' z' w') x' m' (inst2 p j (pairT i' u')),
      weighted_at d U w' x' m' j,e]
    using [subst_matEq,subst_matMul,subst_scaleMat,subst_multiply,subst_inst2]
  exact matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) (act.andE₂.allOpen.wk.impE hj))
    (matEq_symm (scale_product _ _ _ _ _ _ _))

private theorem empty (q c d U : PTm 2) (N u z w x m : PTm n) :
    Γ ⊢[PRAAx] matEq (weighted (convolution q c d) U N (convolutionData zero u z w) x m)
      (zeroMat m m) m m := by
  ipra_binduct N using [subst_matEq,subst_weighted,subst_convolutionData,subst_zeroMat]
  · exact matSum_zero _ _ _
  · ipra_step [ih] using [subst_matEq,subst_weighted,subst_convolutionData,subst_zeroMat]
    refine matEq_trans (matSum_succ _ _ _ _) ?_
    refine matEq_trans (matAdd_congr_matEq ih ?_) (matAdd_zero_left _ _ _)
    ipra_scope j sh Δ shifting [u,z,w]
    have e := (convolution_at (Γ := Δ) q c d j zero u' z' w').eqTrans
      ((RationalFiniteSum.sum_zero _ _).eqTrans
        ((natCode_zero_eq_scalarZero.eqTrans scalarZero_eq_integerCode_zero).eqSymm))
    ipra_rw [weighted_at (convolution q c d) U _ _ _ _,e] using [subst_matEq,subst_scaleMat]
    exact scale_zero _ _ _

private theorem increment (q c d U : PTm 2) (N i u z w x m : PTm n) :
    Γ ⊢[PRAAx] matEq (weighted (convolution q c d) U N (convolutionData (succ i) u z w) x m)
      (matAdd (weighted (convolution q c d) U N (convolutionData i u z w) x m)
        (weighted (row q c d) U N (convolutionData i u z w) x m) m m) m m := by
  apply weighted_add
  ipra_enter [_hg] using [subst_inst2,subst_convolutionData,subst_add]
  exact (convolution_at _ _ _ _ _ _ _ _).eqTrans
    ((RationalFiniteSum.sum_succ _ _ _).eqTrans
      (add_congr (convolution_at _ _ _ _ _ _ _ _).eqSymm (row_at _ _ _ _ _ _ _ _).eqSymm))

theorem weighted_prefix_product (c d : PTm 2) (z w J : PTm n)
    (act : Γ ⊢[PRAAx] leftAction U p q N m x u) :
    Γ ⊢[PRAAx] le J N ⟶ matEq
      (matMul (weighted c U J z x m) (weighted d U N w x m) m m m)
      (weighted (convolution q c d) U N (convolutionData J u z w) x m) m m := by
  ipra_binduct J using [subst_matEq,subst_matMul,subst_weighted,subst_convolutionData]
  · refine .impI (matEq_trans (matMul_congr_left _ _ _ _ (matSum_zero _ _ _)) ?_)
    exact matEq_trans (matMul_zero_left _ _ _ _) (matEq_symm (empty _ _ _ _ _ _ _ _ _ _))
  · ipra_step [ih] with [act] using [subst_leftAction,subst_matEq,subst_matMul,subst_weighted,
      subst_convolutionData]
    refine .impI ?_
    refine matEq_trans (matMul_congr_left _ _ _ _ (matSum_succ _ _ _ _)) ?_
    refine matEq_trans (matMul_add_left _ _ _ _ _ _) ?_
    refine matEq_trans (matAdd_congr_matEq (ih.wk.impE (le_of_lt Prf.hyp0)) ?_)
      (matEq_symm (increment _ _ _ _ _ _ _ _ _ _ _))
    ipra_rw [weighted_at c U _ _ _ _] using [subst_matEq,subst_matMul]
    exact product_row c d _ _ (action_at act.wk Prf.hyp0)

theorem weighted_product (c d : PTm 2) (z w : PTm n)
    (act : Γ ⊢[PRAAx] leftAction U p q N m x u) :
    Γ ⊢[PRAAx] matEq (matMul (weighted c U N z x m) (weighted d U N w x m) m m m)
      (weighted (convolution q c d) U N (convolutionData N u z w) x m) m m :=
  (weighted_prefix_product c d z w N act).impE (le_refl N)

#print axioms weighted_add
#print axioms weighted_product

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
