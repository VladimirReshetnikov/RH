import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicConjugation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerProduct

/-! # Powers and periods of a Kronecker product

Each factor can be raised to the same exponent separately. In
particular the product of any two periods is a common period. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalKroneckerProduct (matKron subst_matKron matKron_id matMul_matKron matKron_congr_matEq)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {U V m r D E N : PTm n}

theorem power_matKron (U V m r i : PTm n) :
    Γ ⊢[PRAAx] matEq (power (matKron U V m m r r) (m*r) i)
      (matKron (power U m i) (power V r i) m m r r) (m*r) (m*r) := by
  ipra_binduct i using [subst_power,subst_matEq,subst_matKron]
  · ipra_rw* [power_zero] using [subst_matEq,subst_matKron]
    exact matEq_symm (matKron_id _ _)
  · ipra_step [ih] using [subst_power,subst_matEq,subst_matKron]
    ipra_rw* [power_succ] using [subst_matEq,subst_matKron]
    exact matEq_trans (matMul_congr_right _ _ _ _ ih) (matMul_matKron _ _ _ _ _ _ _ _ _ _)

theorem period_matKron_same (hu : Γ ⊢[PRAAx] matEq (power U m N) (identityMat m) m m)
    (hv : Γ ⊢[PRAAx] matEq (power V r N) (identityMat r) r r) :
    Γ ⊢[PRAAx] matEq (power (matKron U V m m r r) (m*r) N) (identityMat (m*r)) (m*r) (m*r) :=
  matEq_trans (power_matKron U V m r N)
    (matEq_trans (matKron_congr_matEq hu hv) (matKron_id m r))

theorem period_matKron (hu : Γ ⊢[PRAAx] matEq (power U m D) (identityMat m) m m)
    (hv : Γ ⊢[PRAAx] matEq (power V r E) (identityMat r) r r) :
    Γ ⊢[PRAAx] matEq (power (matKron U V m m r r) (m*r) (D*E)) (identityMat (m*r)) (m*r) (m*r) :=
  period_matKron_same (common_period (r := D) (s := E) (.orI₁ hu)) (period_multiple D hv)

#print axioms power_matKron
#print axioms period_matKron_same
#print axioms period_matKron

end LeanProofs.IPRA.Analysis.RationalCyclicAction
