import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEqualizerTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentTrace

/-! # Multiplication and subtraction of tensor pairs

The operator X ⊗ Yᵀ acts by Z ↦ XZY. In a product of two such
operators the second factors therefore multiply in reverse order. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalEqualizerTrace

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalIndependentColumns (idempotent)
open RationalKroneckerProduct (matKron_congr_matEq matMul_matKron matKron_sub_left matKron_sub_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub transpose_matSub)
open RationalMatrixTranspose (transpose_congr_matEq transpose_matMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y U V m : PTm n}

theorem pair_congr (hx : Γ ⊢[PRAAx] matEq X U m m) (hy : Γ ⊢[PRAAx] matEq Y V m m) :
    Γ ⊢[PRAAx] matEq (pair X Y m) (pair U V m) (m*m) (m*m) :=
  matKron_congr_matEq hx (transpose_congr_matEq hy)

theorem pair_mul (X Y U V m : PTm n) :
    let d := m*m
    Γ ⊢[PRAAx] matEq (matMul (pair X Y m) (pair U V m) d d d)
      (pair (matMul X U m m m) (matMul V Y m m m) m) d d :=
  matEq_trans (matMul_matKron X (transpose Y m m) U (transpose V m m) m m m m m m)
    (matKron_congr_matEq (matEq_refl _ _ _) (matEq_symm (transpose_matMul V Y m m m)))

theorem pair_idempotent (hx : Γ ⊢[PRAAx] idempotent X m) (hy : Γ ⊢[PRAAx] idempotent Y m) :
    Γ ⊢[PRAAx] idempotent (pair X Y m) (m*m) :=
  matEq_trans (pair_mul X Y X Y m) (pair_congr hx hy)

theorem pair_sub_left (X U Y m : PTm n) :
    let d := m*m
    Γ ⊢[PRAAx] matEq (pair (matSub X U m m) Y m)
      (matSub (pair X Y m) (pair U Y m) d d) d d :=
  matKron_sub_left X U (transpose Y m m) m m m m

theorem pair_sub_right (X Y V m : PTm n) :
    let d := m*m
    Γ ⊢[PRAAx] matEq (pair X (matSub Y V m m) m)
      (matSub (pair X Y m) (pair X V m) d d) d d :=
  matEq_trans (matKron_congr_matEq (matEq_refl X m m) (transpose_matSub Y V m m))
    (matKron_sub_right _ _ _ _ _ _ _)

#print axioms pair_congr
#print axioms pair_mul
#print axioms pair_idempotent
#print axioms pair_sub_left
#print axioms pair_sub_right

end LeanProofs.IPRA.Analysis.RationalEqualizerTrace
