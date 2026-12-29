import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedTraces

/-! # Cyclicity of power traces

For rectangular factors the traces of positive powers agree even
when the two products have different dimensions. For square factors
the identity extends to the zeroth power. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_congr_matEq
  matTrace_mul_cyclic)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem trace_power_succ_cyclic (X Y m k i : PTm n) :
    Γ ⊢[PRAAx] matTrace (power (matMul X Y m k m) m (succ i)) m ≐
      matTrace (power (matMul Y X k m k) k (succ i)) k := by
  ipra_rw [power_succ (matMul X Y m k m) m i,power_succ (matMul Y X k m k) k i]
    using [subst_matTrace]
  have e := power_intertwine (Γ := Γ) i (matMul_assoc X Y X m k m k)
  refine (matTrace_congr_matEq (matMul_assoc X Y _ m k m m)).eqTrans ?_
  refine (matTrace_mul_cyclic X _ m k).eqTrans ?_
  exact matTrace_congr_matEq (matEq_trans (matMul_replace_right Y k e)
    (matEq_symm (matMul_assoc Y X _ k m k k)))

theorem trace_power_cyclic (X Y m i : PTm n) :
    Γ ⊢[PRAAx] matTrace (power (matMul X Y m m m) m i) m ≐
      matTrace (power (matMul Y X m m m) m i) m := by
  ipra_induct i using [subst_matTrace,subst_power,subst_matMul]
  · ipra_rw [power_zero (matMul X Y m m m) m,power_zero (matMul Y X m m m) m]
      using [subst_matTrace]
  · ipra_step [_ih]
    exact trace_power_succ_cyclic _ _ _ _ _

#print axioms trace_power_succ_cyclic
#print axioms trace_power_cyclic

end LeanProofs.IPRA.Analysis.RationalCyclicAction
