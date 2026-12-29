import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerSignature
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerTraces
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPowerReduction

/-! # Every trace digit from the first power traces

For positive dimension, agreement of the first m traces over the
rationals fixes every power trace. A single polynomial of degree
less than m represents the requested power on both matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 20200

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra


open RationalDivision (rationalEq_symm)
open RationalMatrixAlgebra
open RationalMatrixHorner (companionCoefficients common_power_reduction
  trace_scalarHorner_of_sameTraces subst_scalarHorner)
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq subst_matTrace)
open RationalMatrixValuation (traceSignature traceSignature_ext traceDigit subst_traceDigit)
open RationalPrimeDivisibility (subst_scalarResidue)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B m : PTm n}

theorem sameTraces.symm (tr : Γ ⊢[PRAAx] sameTraces A B m) :
    Γ ⊢[PRAAx] sameTraces B A m :=
  .allI (.impI (rationalEq_symm (tr.allOpen.wk.impE .hyp0)))

theorem sameTraces.power (i : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (tr : Γ ⊢[PRAAx] sameTraces A B m) :
    Γ ⊢[PRAAx] matTrace (power A m i) m ≐ matTrace (power B m i) m := by
  obtain ⟨y,e⟩ := common_power_reduction i hm tr
  have eq := trace_scalarHorner_of_sameTraces companionCoefficients y tr (Common.predecessor_le m)
  ipra_rw [← Common.pos_of_one_le hm] at eq using [subst_matTrace,subst_scalarHorner]
  exact ipra_chain [matTrace_congr_matEq e.andE₁,eq,← matTrace_congr_matEq e.andE₂]

theorem sameTraces.signature (p k N : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (tr : Γ ⊢[PRAAx] sameTraces A B m) :
    Γ ⊢[PRAAx] traceSignature p k m N A ≐ traceSignature p k m N B := by
  apply traceSignature_ext
  ipra_enter [_hi] with [hm,tr] using [subst_sameTraces,subst_traceDigit]
  unfold traceDigit
  ipra_rw [sameTraces.power (succ (var 0)) hm tr] using [subst_scalarResidue]

#print axioms sameTraces.symm
#print axioms sameTraces.power
#print axioms sameTraces.signature

end LeanProofs.IPRA.Analysis.RationalCyclicAction
