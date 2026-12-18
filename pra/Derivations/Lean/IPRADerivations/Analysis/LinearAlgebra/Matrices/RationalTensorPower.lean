import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentBasis
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.InductTactics

/-! # Tensor powers of a rational square matrix

The empty power acts on one coordinate. Appending a factor makes its
coordinate the low digit, so the previous index i and the new index j
occupy the row i*m+j. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Analysis.RationalTensorPower

open_ipra
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (idempotent rank_kron rank_identity)
open RationalIdempotentBasis (rank subst_rank)
open RationalKroneckerProduct (matKron subst_matKron matKron_congr_matEq matMul_matKron symmetric_matKron)
open RationalMatrixAlgebra
open RationalSymmetricFactorization (symmetric subst_symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C m : PTm n}

private def step : PTm 3 :=
  let m := sndT (var 2)
  let d := pw m (var 0)
  matKron (var 1) (fstT (var 2)) d d m m

def power (A m f : PTm n) := ap2 (rec2 (identityMat one) step) f (pairT A m)

ipra_subst power

theorem power_zero (A m : PTm n) :
    Γ ⊢[PRAAx] power A m zero ≐ identityMat one := by
  ipra_eval [power,subst_identityMat]

theorem power_succ (A m f : PTm n) :
    Γ ⊢[PRAAx] power A m (succ f) ≐ matKron (power A m f) A (pw m f) (pw m f) m m := by
  ipra_eval [power,step,subst_matKron,subst_ap2]

theorem power_mul (f : PTm n) (h : Γ ⊢[PRAAx] matEq (matMul A B m m m) C m m) :
    let d := pw m f
    Γ ⊢[PRAAx] matEq (matMul (power A m f) (power B m f) d d d) (power C m f) d d := by
  dsimp only
  ipra_binduct f using [subst_power,subst_matMul,subst_matEq,subst_ap2]
  · ipra_rw [power_zero,power_zero,power_zero,pw_zero] using [subst_matEq,subst_matMul]
    exact matMul_id_left _ _ _
  · ipra_step [ih] with [h] using [subst_power,subst_matMul,subst_matEq,subst_ap2]
    ipra_rw [power_succ,power_succ,power_succ,pw_succ] using [subst_matEq,subst_matMul]
    exact matEq_trans (matMul_matKron _ _ _ _ _ _ _ _ _ _) (matKron_congr_matEq ih h)

theorem power_idempotent (f : PTm n) (h : Γ ⊢[PRAAx] idempotent A m) :
    Γ ⊢[PRAAx] idempotent (power A m f) (pw m f) :=
  power_mul f h

theorem power_symmetric (f : PTm n) (h : Γ ⊢[PRAAx] symmetric A m) :
    Γ ⊢[PRAAx] symmetric (power A m f) (pw m f) := by
  ipra_binduct f using [subst_power,subst_symmetric,subst_ap2]
  · ipra_rw [power_zero,pw_zero] using [subst_symmetric]
    exact sym _
  · ipra_step [ih] with [h] using [subst_symmetric,subst_power,subst_ap2]
    ipra_rw [power_succ,pw_succ] using [subst_symmetric]
    exact symmetric_matKron _ _ _ _ ih h

theorem rank_power (A m f : PTm n) :
    Γ ⊢[PRAAx] rank (power A m f) (pw m f) ≐ pw (rank A m) f := by
  ipra_induct f using [subst_power,subst_rank,subst_ap2]
  · ipra_rw [power_zero,pw_zero,pw_zero] using [subst_rank]
    exact rank_identity one
  · ipra_step [ih] using [subst_power,subst_rank,subst_ap2]
    ipra_rw [power_succ,pw_succ,pw_succ] using [subst_rank]
    exact (rank_kron _ _ _ _ (sym _) (pivots _) (sym _) (pivots _) (sym _) (pivots _)).eqTrans
      (congrMul ih (.eqRefl _))

#print axioms power_idempotent
#print axioms power_symmetric
#print axioms rank_power

end LeanProofs.IPRA.Analysis.RationalTensorPower
