import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling

/-! # Sum and average of a constant matrix family

The matrices need only agree entrywise as rationals. The sum formula
includes the empty family. The average requires a positive length. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd_congr_matEq)
open RationalDivision (rationalEq_refl)
open RationalGreedySubspaceSelection (matAvg matSum subst_matSum matSum_zero matSum_succ)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_congr_matEq)
open RationalNaturalScaling (scale_zero scale_succ divide_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {N x A m j : PTm n}

def constantMatrices (F : PTm 2) (N x A m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    matEq (inst2 F (var 0) (Syn.shift x)) (Syn.shift A) (Syn.shift m) (Syn.shift m))

ipra_subst constantMatrices [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_matEq]

theorem constantMatrices_at (h : Γ ⊢[PRAAx] constantMatrices F N x A m)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (inst2 F j x) A m m := by
  ipra_elim h at j with [hj] using [constantMatrices,subst_inst2,subst_matEq]

theorem matSum_constant (h : Γ ⊢[PRAAx] constantMatrices F N x A m) :
    Γ ⊢[PRAAx] matEq (matSum F N x m) (scaleMat (natCode N) A m m) m m := by
  ipra_binduct_upto N using [subst_matEq,subst_matSum,subst_scaleMat,subst_natCode]
  · exact matEq_trans (matSum_zero _ _ _) (matEq_symm (scale_zero _ _ _))
  · ipra_step [ih,hj] with [h] using [subst_constantMatrices,subst_matEq,subst_matSum,
      subst_scaleMat,subst_natCode]
    exact ipra_chain matEq_trans [matSum_succ _ _ _ _,
      matAdd_congr_matEq ih (constantMatrices_at h hj),scale_succ _ _ _ _]

theorem matAvg_constant (hN : Γ ⊢[PRAAx] le one N) (h : Γ ⊢[PRAAx] constantMatrices F N x A m) :
    Γ ⊢[PRAAx] matEq (matAvg F N x m) A m m :=
  matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) (matSum_constant h))
    (divide_scale N A m m hN)

#print axioms constantMatrices_at
#print axioms matSum_constant
#print axioms matAvg_constant

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
