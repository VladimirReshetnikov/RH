import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling

/-! # Summing matrices that fix the same columns

The sum acts on the fixed columns by the size of the family. For a
nonempty family its average fixes the columns as well. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matMul_zero_left matAdd_congr_matEq)
open RationalDivision (rationalEq_refl)
open RationalGreedySubspaceSelection (matSum matSum_zero matSum_succ subst_matSum matAvg)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_left)
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_mul_right scaleMat_congr_matEq)
open RationalNaturalScaling (scale_zero scale_succ divide_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U : PTm 2} {N x V m d i : PTm n}

def fixesColumns (U : PTm 2) (N x V m d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    matEq (matMul (inst2 U (var 0) (Syn.shift x)) (Syn.shift V) (Syn.shift m)
      (Syn.shift m) (Syn.shift d)) (Syn.shift V) (Syn.shift m) (Syn.shift d))

ipra_subst fixesColumns [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_matMul,subst_inst2]

theorem fixesColumns_at (h : Γ ⊢[PRAAx] fixesColumns U N x V m d)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] matEq (matMul (inst2 U i x) V m m d) V m d := by
  ipra_elim h at i with [hi] using [fixesColumns,subst_matEq,subst_matMul,subst_inst2]

theorem fixedColumns_sum (h : Γ ⊢[PRAAx] fixesColumns U N x V m d) :
    Γ ⊢[PRAAx] matEq (matMul (matSum U N x m) V m m d) (scaleMat (natCode N) V m d) m d := by
  ipra_binduct_upto N using [subst_matEq,subst_matMul,subst_matSum,subst_scaleMat,subst_natCode]
  · exact ipra_chain matEq_trans [matMul_congr_left V m m d (matSum_zero U x m),
      matMul_zero_left m m d V,matEq_symm (scale_zero V m d)]
  · ipra_step [ih,hi] with [h] using [subst_fixesColumns,subst_matEq,subst_matMul,subst_matSum,
      subst_scaleMat,subst_natCode]
    exact ipra_chain matEq_trans [matMul_congr_left _ _ _ _ (matSum_succ U _ _ _),
      matMul_add_left _ _ _ _ _ _,matAdd_congr_matEq ih (fixesColumns_at h hi),scale_succ _ _ _ _]

theorem fixedColumns_avg (hn : Γ ⊢[PRAAx] le one N) (h : Γ ⊢[PRAAx] fixesColumns U N x V m d) :
    Γ ⊢[PRAAx] matEq (matMul (matAvg U N x m) V m m d) V m d :=
  ipra_chain matEq_trans [scaleMat_mul_right _ (matSum U N x m) V m m d,
    scaleMat_congr_matEq (rationalEq_refl _) (fixedColumns_sum h),divide_scale N V m d hn]

#print axioms fixesColumns_at
#print axioms fixedColumns_sum
#print axioms fixedColumns_avg

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
