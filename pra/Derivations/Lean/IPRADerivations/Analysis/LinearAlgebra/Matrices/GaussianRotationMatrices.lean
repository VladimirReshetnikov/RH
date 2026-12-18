import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixPartsAdjoint
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRotationTests

/-! # Concrete Gaussian matrices for the two sampled rotation tests

Given V, W and U at complex dimension s, compute I − V*V and
VW − U with the Gaussian matrix operations. Coordinate agreement
for these residuals follows from agreement for the inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadCodedMatrixAlgebra (matId subst_matId matSub subst_matSub)
open SpreadOrthogonalProjector (adjoint subst_adjoint)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open RationalBlockTriangular (matAdd_congr_matEq matNeg_congr_matEq)
open RationalLocalExceptional (matMul_neg_left)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub_congr_matEq)
open RationalRealification (adjoint_id_metric realPart imagPart)
open private matNeg_neg from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)} {T Z X Y P Q : PTm 2}
  {m s k A B C D U V W t z x y p q J : PTm n}

theorem parts_adjoint_product (l : Γ ⊢[PRAAx] parts V A B m s)
    (r : Γ ⊢[PRAAx] parts W C D m k) :
    let G := identityMat m
    let H := identityMat s
    Γ ⊢[PRAAx] parts (rightMap (adjoint V m s) W s m k)
      (realPart G H A B C D m s k) (imagPart G H A B C D m s k) s k := by
  have a := matEq_symm (adjoint_id_metric (Γ := Γ) A m s)
  have b := matEq_symm (adjoint_id_metric (Γ := Γ) B m s)
  refine parts_congr (parts_product (parts_adjoint l) r) ?_ ?_
  · refine matAdd_congr_matEq (matMul_congr_left C s m k a) ?_
    exact matEq_trans (matNeg_congr_matEq (matMul_neg_left _ _ _ _ _))
      (matEq_trans (matNeg_neg _ _ _) (matMul_congr_left D s m k b))
  · refine matAdd_congr_matEq (matMul_congr_left D s m k a) ?_
    exact matEq_trans (matMul_neg_left _ _ _ _ _)
      (matNeg_congr_matEq (matMul_congr_left C s m k b))

def defect (V s : PTm n) :=
  matSub (matId s) (rightMap (adjoint V s s) V s s s) s s

def residual (V W U s : PTm n) := matSub (rightMap V W s s s) U s s

ipra_subst defect [subst_matSub,subst_matId,subst_rightMap,subst_adjoint]
ipra_subst residual [subst_matSub,subst_rightMap]

theorem defect_parts (h : Γ ⊢[PRAAx] parts V A B s s) :
    Γ ⊢[PRAAx] defectParts (defect V s) A B s :=
  parts_sub (parts_id s) (parts_adjoint_product h h)

theorem residual_parts {E F : PTm n} (v : Γ ⊢[PRAAx] parts V A B s s)
    (w : Γ ⊢[PRAAx] parts W C D s s) (u : Γ ⊢[PRAAx] parts U E F s s) :
    Γ ⊢[PRAAx] residualParts (residual V W U s) A B C D E F s :=
  parts_sub (parts_product v w) u

def defects (T : PTm 2) : PTm 2 :=
  defect (inst2 T (var 0) (sndT (var 1))) (fstT (var 1))

def residuals (T Z : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let r := sndT (var 1)
  residual (inst2 T (var 0) (fstT r)) (sndT a) (inst2 Z (var 0) (sndT r)) (fstT a)

def residualData (s W t z : PTm n) := pairT (pairT s W) (pairT t z)

ipra_subst residualData

theorem defects_at (T : PTm 2) (s t i : PTm n) :
    Γ ⊢[PRAAx] inst2 (defects T) i (pairT s t) ≐ defect (inst2 T i t) s := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT s t] (defects T) ≐ _
  simp only [defects,subst_defect,subst_inst2,subst_sndT,subst_fstT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_defect,subst_inst2]

theorem residuals_at (T Z : PTm 2) (s W t z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (residuals T Z) i (residualData s W t z) ≐
      residual (inst2 T i t) W (inst2 Z i z) s := by
  change Γ ⊢[PRAAx] Syn.subst ![i,residualData s W t z] (residuals T Z) ≐ _
  simp only [residuals,subst_residual,subst_inst2,subst_sndT,subst_fstT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [residualData,subst_residual,subst_inst2]

theorem defects_of_parts (v : Γ ⊢[PRAAx] familyParts T X Y s J t x y) :
    Γ ⊢[PRAAx] defectMatrices (defects T) X Y s J (pairT s t) x y := by
  unfold defectMatrices
  ipra_enter [hi] with [v] using [subst_defectParts,subst_inst2,subst_familyParts]
  ipra_rw [defects_at _ _ _ _] using [subst_defectParts]
  exact defect_parts (familyParts_at v hi)

theorem residuals_of_parts (v : Γ ⊢[PRAAx] familyParts T X Y s J t x y)
    (w : Γ ⊢[PRAAx] parts W A B s s) (u : Γ ⊢[PRAAx] familyParts Z P Q s J z p q) :
    Γ ⊢[PRAAx] residualMatrices (residuals T Z) X Y P Q A B s J (residualData s W t z) x y p q := by
  unfold residualMatrices
  ipra_enter [hi] with [v,w,u] using [subst_residualParts,subst_inst2,subst_familyParts,subst_parts,
    subst_residualData]
  ipra_rw [residuals_at _ _ _ _ _ _ _] using [subst_residualParts]
  exact residual_parts (familyParts_at v hi) w (familyParts_at u hi)

#print axioms parts_adjoint_product
#print axioms defects_of_parts
#print axioms residuals_of_parts

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
