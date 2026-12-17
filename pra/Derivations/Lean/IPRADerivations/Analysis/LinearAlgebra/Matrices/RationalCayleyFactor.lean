import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCayleyShear

/-! # A Cayley shear through an isotropic subspace

A factorization M = AU with UA = 0 and AᵀGA = 0 gives the isometry.
Any second factorization M = BV computes its action on B-perpendicular
columns without changing the ambient transformation. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalCayley

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockTriangular (zeroMat subst_zeroMat matMul_zero_left matMul_zero_right
  matAdd matAdd_congr_matEq matAdd_zero_right)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_matMul)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G M A U X m w k : PTm n}

def perpendicular (G A X m w k : PTm n) :=
  matEq (matMul (matMul (transpose A m w) G w m m) X w m k) (zeroMat w k) w k

ipra_subst perpendicular [subst_matEq, subst_matMul, subst_transpose, subst_zeroMat]

theorem factor_kills (nil : Γ ⊢[PRAAx] matEq (matMul U A w m w) (zeroMat w w) w w) :
    Γ ⊢[PRAAx] matEq (matMul (matMul A U m w m) A m m w) (zeroMat m w) m w :=
  matEq_trans (matMul_assoc _ _ _ _ _ _ _)
    (matEq_trans (matMul_congr_right A m w w nil) (matMul_zero_right _ _ _ _))

theorem factor_square_zero (nil : Γ ⊢[PRAAx] matEq (matMul U A w m w) (zeroMat w w) w w) :
    let M := matMul A U m w m
    Γ ⊢[PRAAx] matEq (matMul M M m m m) (zeroMat m m) m m :=
  matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
    (matEq_trans (matMul_congr_left U m w m (factor_kills nil)) (matMul_zero_left _ _ _ _))

theorem factor_perp (fac : Γ ⊢[PRAAx] matEq M (matMul A U m w m) m m)
    (perp : Γ ⊢[PRAAx] perpendicular G A X m w k) :
    Γ ⊢[PRAAx] perpendicular G M X m m k := by
  let T := transpose U w m
  have eq := matEq_trans (transpose_congr_matEq fac) (transpose_matMul A U m w m)
  have step := matEq_trans (matMul_congr_left G m m m eq)
    (matMul_assoc T (transpose A m w) G m w m m)
  exact matEq_trans (matMul_congr_left X m m k step)
    (matEq_trans (matMul_assoc T _ X m w m k)
      (matEq_trans (matMul_congr_right T m w k perp) (matMul_zero_right _ _ _ _)))

theorem factor_isotropic (U : PTm n)
    (iso : Γ ⊢[PRAAx] matEq (metricGram G A m w) (zeroMat w w) w w) :
    Γ ⊢[PRAAx] matEq (metricGram G (matMul A U m w m) m m) (zeroMat m m) m m :=
  matEq_trans (matEq_symm (matMul_assoc _ A U m m w m))
    (matEq_trans (matMul_congr_left U m w m (factor_perp (matEq_refl _ _ _) iso))
      (matMul_zero_left _ _ _ _))

theorem factor_isometry (sym : Γ ⊢[PRAAx] symmetric G m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (nil : Γ ⊢[PRAAx] matEq (matMul U A w m w) (zeroMat w w) w w)
    (iso : Γ ⊢[PRAAx] matEq (metricGram G A m w) (zeroMat w w) w w) :
    Γ ⊢[PRAAx] matEq (metricGram G (shear G (matMul A U m w m) m) m m) G m m :=
  shear_isometry sym nz (factor_square_zero nil) (factor_isotropic U iso)

theorem factor_apply (mm : Γ ⊢[PRAAx] matEq (matMul M M m m m) (zeroMat m m) m m)
    (iso : Γ ⊢[PRAAx] matEq (metricGram G M m m) (zeroMat m m) m m)
    (fac : Γ ⊢[PRAAx] matEq M (matMul A U m w m) m m)
    (perp : Γ ⊢[PRAAx] perpendicular G A X m w k) :
    Γ ⊢[PRAAx] matEq (matMul (shear G M m) X m m k)
      (matAdd X (matMul A (matMul U X w m k) m w k) m k) m k :=
  matEq_trans (shear_apply mm iso (factor_perp fac perp))
    (matAdd_congr_matEq (matEq_refl X m k)
      (matEq_trans (matMul_congr_left X m m k fac) (matMul_assoc A U X m w m k)))

theorem factor_fixes (mm : Γ ⊢[PRAAx] matEq (matMul M M m m m) (zeroMat m m) m m)
    (iso : Γ ⊢[PRAAx] matEq (metricGram G M m m) (zeroMat m m) m m)
    (fac : Γ ⊢[PRAAx] matEq M (matMul A U m w m) m m)
    (nil : Γ ⊢[PRAAx] matEq (matMul U A w m w) (zeroMat w w) w w)
    (sub : Γ ⊢[PRAAx] matEq (metricGram G A m w) (zeroMat w w) w w) :
    Γ ⊢[PRAAx] matEq (matMul (shear G M m) A m m w) A m w :=
  matEq_trans (shear_apply mm iso (factor_perp fac sub))
    (matEq_trans (matAdd_congr_matEq (matEq_refl A m w)
      (matEq_trans (matMul_congr_left A m m w fac) (factor_kills nil))) (matAdd_zero_right _ _ _))

#print axioms factor_kills
#print axioms factor_square_zero
#print axioms factor_perp
#print axioms factor_isotropic
#print axioms factor_isometry
#print axioms factor_apply
#print axioms factor_fixes

end LeanProofs.IPRA.Analysis.RationalCayley
