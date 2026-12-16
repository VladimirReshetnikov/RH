import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedMatrixSum

/-! # Exact weighted error in a compressed matrix family -/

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

def defectData (L R m t x y : PTm n) := pairT (pairT L R) (pairT (pairT m t) (pairT x y))

ipra_subst defectData

def defectBody (U B : PTm 2) : PTm 2 :=
  let i := var 0
  let lr := fstT (var 1)
  let mt := fstT (sndT (var 1))
  let xy := sndT (sndT (var 1))
  let m := fstT mt
  let t := sndT mt
  matSub (matMul (matMul (fstT lr) (inst2 U i (fstT xy)) m t t) (sndT lr) m t m)
    (inst2 B i (sndT xy)) m m

theorem defect_at (U B : PTm 2) (L R m t x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (defectBody U B) i (defectData L R m t x y) ≐
      matSub (matMul (matMul L (inst2 U i x) m t t) R m t m) (inst2 B i y) m m := by
  change Γ ⊢[PRAAx] Syn.subst ![i,defectData L R m t x y] (defectBody U B) ≐ _
  simp only [defectBody,subst_matSub,subst_matMul,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [defectData,subst_matSub,subst_matMul,subst_inst2]

theorem split_scaled (a L R M B m t : PTm n) :
    let X := matMul (matMul L M m t t) R m t m
    Γ ⊢[PRAAx] matEq (matMul (matMul L (scaleMat a M t t) m t t) R m t m)
      (matAdd (scaleMat a (matSub X B m m) m m) (scaleMat a B m m) m m) m m := by
  intro X
  refine matEq_trans (matMul_congr_left R m t m (scaleMat_mul_left _ _ _ _ _ _)) ?_
  refine matEq_trans (scaleMat_mul_right _ _ _ _ _ _) ?_
  exact matEq_trans (scaleMat_congr_matEq (rationalEq_refl a)
    (matEq_symm (matAdd_sub_cancel X B m m))) (scaleMat_add _ _ _ _ _)

theorem weighted_split (c U B : PTm 2) (L R m t N w x y : PTm n) :
    Γ ⊢[PRAAx] splitFactors (weightedBody c U) (weightedBody c (defectBody U B)) (weightedBody c B)
      L R m t N (data w x t) (data w (defectData L R m t x y) m) (data w y m) := by
  unfold splitFactors
  ipra_enter [hi] using [subst_matEq,subst_matMul,subst_matAdd,subst_inst2,subst_data,subst_defectData]
  ipra_rw [weighted_at c U _ _ _ _, weighted_at c (defectBody U B) _ _ _ _, weighted_at c B _ _ _ _,
    defect_at U B _ _ _ _ _ _ _] using [subst_matEq,subst_matMul,subst_matAdd,subst_scaleMat]
  exact split_scaled _ _ _ _ _ _ _

def weightedDefect (c U B : PTm 2) (L R m t N w x y : PTm n) :=
  weighted c (defectBody U B) N w (defectData L R m t x y) m

ipra_subst weightedDefect [subst_weighted,subst_defectData]

theorem weighted_compression (c U B : PTm 2) (L R m t N w x y : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (matMul L (weighted c U N w x t) m t t) R m t m)
      (matAdd (weightedDefect c U B L R m t N w x y) (weighted c B N w y m) m m) m m :=
  (split_sum (weighted_split c U B L R m t N w x y) N).impE (le_refl N)

#print axioms weighted_compression

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
