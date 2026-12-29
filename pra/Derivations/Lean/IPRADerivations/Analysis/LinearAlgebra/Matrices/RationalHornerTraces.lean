import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalTraceDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerTrace

/-! # Polynomial traces from the first power traces

After k coefficients pair the partial value with the remaining
power A^(d+1−k). Each new coefficient contributes a scalar multiple
of one power trace. The last coefficient contributes the same
multiple of the dimension for both matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 25500

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra
open RationalAlgebra (add_congr)
open RationalCyclicAction (power subst_power power_zero power_succ sameTraces
  subst_sameTraces power_trace_at)
open RationalDivision (multiply_rationalEq_congr rationalEq_refl)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq subst_matTrace)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B m d k : PTm n}

private theorem paired_prefix (F : PTm 2) (y : PTm n)
    (h : Γ ⊢[PRAAx] sameTraces A B m) (hd : Γ ⊢[PRAAx] le d m) (hk : Γ ⊢[PRAAx] le k d) :
    Γ ⊢[PRAAx] matTrace (matMul (scalarHorner F A m d y k) (power A m (succ (monus d k))) m m m) m ≐
      matTrace (matMul (scalarHorner F B m d y k) (power B m (succ (monus d k))) m m m) m := by
  ipra_induct_upto k (trivial) using [subst_matTrace,subst_matMul,subst_scalarHorner,subst_power]
  · have z (X Y : PTm n) := (matTrace_congr_matEq (matMul_congr_left Y m m m
      (scalarHorner_zero (Γ := Γ) F X m d y))).eqTrans (trace_zero Y m)
    exact (z A _).eqTrans (z B _).eqSymm
  ipra_step [ih,hi] with [h,hd,hk] using
    [subst_matTrace,subst_matMul,subst_scalarHorner,subst_power,subst_sameTraces]
  ipra_scope i sh Δ shifting [A,B,m,d,y]
  have lt := lt_of_lt_of_le hi hk
  have e := power_trace_at h (lt_of_lt_of_le (Common.monus_succ_lt _ _ lt) hd)
  let j := succ (monus d' (succ i))
  ipra_rw [Common.monus_succ_of_lt lt,power_succ A' m' j,power_succ B' m' j] at ih
    using [subst_matTrace,subst_matMul,subst_power]
  exact ipra_chain [trace_scalarHorner_succ F A' (power A' m' j) m' y' (le_of_lt lt),
    add_congr ih (multiply_rationalEq_congr e (rationalEq_refl _)),
    ← trace_scalarHorner_succ F B' (power B' m' j) m' y' (le_of_lt lt)]

theorem trace_scalarHorner_of_sameTraces (F : PTm 2) (y : PTm n)
    (h : Γ ⊢[PRAAx] sameTraces A B m) (hd : Γ ⊢[PRAAx] le d m) :
    Γ ⊢[PRAAx] matTrace (scalarHorner F A m d y (succ d)) m ≐
      matTrace (scalarHorner F B m d y (succ d)) m := by
  have e := paired_prefix F y h hd (le_refl d)
  ipra_rw [monus_self d,power_succ A m zero,power_succ B m zero,power_zero A m,power_zero B m]
    at e using [subst_matTrace,subst_matMul,subst_power]
  have unit (X : PTm n) := matTrace_congr_matEq (matMul_id_right (Γ := Γ)
    (scalarHorner F X m d y (succ d)) m m)
  exact ipra_chain [← unit A,trace_scalarHorner_succ F A (identityMat m) m y (le_refl d),
    add_congr e (.eqRefl _),← trace_scalarHorner_succ F B (identityMat m) m y (le_refl d),unit B]

#print axioms trace_scalarHorner_of_sameTraces

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
