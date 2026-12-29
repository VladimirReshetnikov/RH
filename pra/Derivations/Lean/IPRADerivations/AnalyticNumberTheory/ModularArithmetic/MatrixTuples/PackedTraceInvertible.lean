import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedEvaluationUnit
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceUnit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTraceUnit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCommonSignatures

/-! # Transferring the local unit test by power traces

A successful test modulo the prime lifts to an exact integral
inverse. The common determinant then supplies an integral inverse
on the other side. -/

set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 22500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalCyclicAction (sameTraces unimodular_of_traces)
open RationalMatrixAlgebra (integralRect)
open RationalMatrixValuation (eqAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m A B : PTm n}

theorem frameTest_of_traces (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (ib : Γ ⊢[PRAAx] integralRect p B m m)
    (tr : Γ ⊢[PRAAx] sameTraces A B m)
    (ua : Γ ⊢[PRAAx] frameTest p m m (localPack p one m m A) ≐ one) :
    Γ ⊢[PRAAx] frameTest p m m (localPack p one m m B) ≐ one := by
  have t : Γ ⊢[PRAAx] frameTest (pw p one) m m (localPack p one m m A) ≐ one := by
    ipra_rw [pw_one p] using [subst_frameTest]
    exact ua
  have u := unimodular_of_traces hp (unimodular_of_frameTest hp (le_refl one) ia t) ib tr
  exact frameTest_of_section hp ib u.andE₂.andE₁ (eqAt hp u.andE₂.andE₂.andE₁)

theorem frameTest_eq_of_traces (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (ib : Γ ⊢[PRAAx] integralRect p B m m)
    (tr : Γ ⊢[PRAAx] sameTraces A B m) :
    Γ ⊢[PRAAx] frameTest p m m (localPack p one m m A) ≐
      frameTest p m m (localPack p one m m B) := by
  ipra_cases (frameTest_cases p m m (localPack p one m m A)) as [off,on] with [hp,ia,ib,tr]
  · ipra_cases (frameTest_cases p m m (localPack p one m m B)) as [zero,unit] with [hp,ia,ib,tr,off]
    · exact off.eqTrans zero.eqSymm
    exact (frameTest_of_traces hp ib ia (sameTraces.symm tr) unit).eqTrans unit.eqSymm
  exact on.eqTrans (frameTest_of_traces hp ia ib tr on).eqSymm

#print axioms frameTest_of_traces
#print axioms frameTest_eq_of_traces

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
