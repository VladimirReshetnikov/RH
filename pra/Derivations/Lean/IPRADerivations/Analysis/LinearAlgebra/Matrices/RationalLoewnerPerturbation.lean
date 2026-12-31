import IPRADerivations.Core.Chain
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLoewnerPrecision
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLoewnerAndFischer

/-! # Perturbing a matrix comparison

The error and the reference matrix may each be bounded by a
multiple of the same metric. Only a one-sided estimate on their
difference is required. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalLoewnerPrecision

open_ipra
open LeanProofs.IPRA.Foundations.Table (subst_cell)
open RationalAlgebra (add_commutative add_congr multiply_add multiply_commutative)
open RationalArgmin (subst_rationalEq)
open RationalArithmetic (add subst_add)
open RationalBlockTriangular (matAdd matAdd_at subst_matAdd)
open RationalDivision (rationalEq_of_eq)
open RationalLoewnerAndFischer (loewnerLe_add loewnerLe_congr_matEq)
open RationalMatrixAlgebra (matEq matEqRow)
open RationalMatrixScaling (scaleMat scaleMat_at subst_scaleMat)
open RationalMatrixTraceAndProjectors (matSub matAdd_sub_cancel)
open RationalPositiveDefiniteEquivalence (loewnerLe)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B H m R e : PTm n}

theorem add_scale (H m k R e : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (scaleMat e H m k) (scaleMat R H m k) m k)
      (scaleMat (add R e) H m k) m k := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] using [subst_matAdd,subst_scaleMat,subst_add,subst_cell,subst_rationalEq]
  apply rationalEq_of_eq
  exact ipra_chain [
    matAdd_at _ _ _ _ _ _ hi hj,
    add_commutative _ _,
    add_congr (scaleMat_at _ _ _ _ _ _ hi hj) (scaleMat_at _ _ _ _ _ _ hi hj),
    add_congr (multiply_commutative _ _) (multiply_commutative _ _),
    (multiply_add _ _ _).eqSymm,
    multiply_commutative _ _,
    (scaleMat_at _ _ _ _ _ _ hi hj).eqSymm]

theorem perturb (bound : Γ ⊢[PRAAx] loewnerLe B (scaleMat R H m m) m)
    (err : Γ ⊢[PRAAx] loewnerLe (matSub A B m m) (scaleMat e H m m) m) :
    Γ ⊢[PRAAx] loewnerLe A (scaleMat (add R e) H m m) m :=
  loewnerLe_congr_matEq (matAdd_sub_cancel _ _ _ _) (add_scale _ _ _ _ _) (loewnerLe_add err bound)

#print axioms add_scale
#print axioms perturb

end LeanProofs.IPRA.Analysis.RationalLoewnerPrecision
