import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEqualizerFit
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentTrace

/-! # Lifting powers and shifts to left multiplication on matrices -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalEqualizerTrace

open_ipra
open RationalBlockTriangular (matAdd matAdd_congr_matEq)
open RationalCyclicAction (power subst_power power_zero power_succ)
open RationalIndependentColumns (idempotent)
open RationalKroneckerProduct (matKron_congr_matEq matKron_id matKron_add_left matKron_scale_left)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T S c e m : PTm n}

theorem left_congr (h : Γ ⊢[PRAAx] matEq T S m m) :
    Γ ⊢[PRAAx] matEq (left T m) (left S m) (m*m) (m*m) :=
  matKron_congr_matEq h (matEq_refl (identityMat m) m m)

theorem left_identity (m : PTm n) :
    Γ ⊢[PRAAx] matEq (left (identityMat m) m) (identityMat (m*m)) (m*m) (m*m) :=
  matKron_id m m

theorem left_idempotent (h : Γ ⊢[PRAAx] idempotent e m) :
    Γ ⊢[PRAAx] idempotent (left e m) (m*m) :=
  matEq_trans (left_mul_left e e m) (left_congr h)

theorem left_power (T m j : PTm n) :
    Γ ⊢[PRAAx] matEq (power (left T m) (m*m) j) (left (power T m j) m) (m*m) (m*m) := by
  ipra_binduct j using [subst_matEq,subst_power,subst_left,PTm.subst_mul]
  · ipra_rw* [power_zero] using [subst_matEq,subst_left]
    exact matEq_symm (left_identity _)
  · ipra_step [ih] using [subst_matEq,subst_power,subst_left,PTm.subst_mul]
    ipra_rw* [power_succ] using [subst_matEq,subst_left]
    exact matEq_trans (matMul_congr_right _ _ _ _ ih) (left_mul_left _ _ _)

theorem left_shift
    (rs : Γ ⊢[PRAAx] matEq (matMul T S m m m) (matAdd (identityMat m) (scaleMat c e m m) m m) m m) :
    let d := m*m
    Γ ⊢[PRAAx] matEq (matMul (left T m) (left S m) d d d)
      (matAdd (identityMat d) (scaleMat c (left e m) d d) d d) d d :=
  ipra_chain matEq_trans [left_mul_left T S m, left_congr rs,
    matKron_add_left (identityMat m) (scaleMat c e m m) (identityMat m) m m m m,
    matAdd_congr_matEq (left_identity m) (matKron_scale_left c e (identityMat m) m m m m)]

#print axioms left_congr
#print axioms left_identity
#print axioms left_idempotent
#print axioms left_power
#print axioms left_shift

end LeanProofs.IPRA.Analysis.RationalEqualizerTrace
