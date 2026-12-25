import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicStride
import IPRADerivations.Core.Gcd

/-! # Exact order of a stride of a periodic matrix

If U has order P = Ns with s positive, then U^s has order N.
Only the test at the single exponent js is needed for exponent j. -/

set_option autoImplicit false
set_option maxHeartbeats 530000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {P N s U m j : PTm n}

theorem order_stride (hs : Γ ⊢[PRAAx] le one s) (level : Γ ⊢[PRAAx] P ≐ N*s)
    (ord : Γ ⊢[PRAAx] Fm.iff (matEq (power U m (j*s)) (identityMat m) m m) (dvd P (j*s))) :
    Γ ⊢[PRAAx] Fm.iff (matEq (power (power U m s) m j) (identityMat m) m m) (dvd N j) := by
  have eq := level.eqTrans (mul_comm _ _)
  have step := power_mul (Γ := Γ) U m s j
  refine .andI (.impI ?_) (.impI ?_)
  · have d := ord.wk.iffMp (matEq_trans (matEq_symm step.wk) .hyp0)
    have e := factor_of_dvd (dvd_congr_left eq.wk (dvd_congr (mul_comm _ _) d))
    exact dvd_of_multiple (Common.mul_cancel_eq (Common.pos_of_one_le hs.wk)
      (e.eqTrans (mul_assoc _ _ _)))
  · refine matEq_trans step.wk (ord.wk.iffMpr (dvd_congr_left eq.wk.eqSymm ?_))
    exact dvd_of_multiple ((mul_comm j s).eqTrans
      ((congrMul (.eqRefl s) (factor_of_dvd Prf.hyp0)).eqTrans (mul_assoc _ _ _).eqSymm))

#print axioms order_stride

end LeanProofs.IPRA.Analysis.RationalCyclicAction
