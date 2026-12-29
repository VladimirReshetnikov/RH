import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPowerTraces
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPowerReduction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedPowerTraces
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTraceTests

/-! # The first mh block power traces determine every later one

The ordinary traces give a common characteristic polynomial.
Reduce the requested power by that polynomial and pair both
remainders with the same repeated block weight. Varying the
weight recovers the whole diagonal block sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1470000
set_option maxRecDepth 27200

namespace LeanProofs.IPRA.Analysis.RationalBlockTrace

open_ipra


open RationalArgmin (subst_rationalEq)
open RationalCyclicAction (power subst_power power_zero)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalMatrixHorner (weightedPowers common_power_reduction companionCoefficients
  subst_scalarHorner)
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_congr_matEq
  matTrace_mul_cyclic matEq_of_trace_tests traceTests)
open RationalStarAlgebraTraceForm (blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m h A B i : PTm n}

theorem weighted_power (D A m h i : PTm n) :
    let t := m*h
    Γ ⊢[PRAAx] matTrace (matMul (power A t i) (blockMetric D m h) t t t) t ≐
      matTrace (matMul (partialTrace (power A t i) m h) D h h h) h :=
  ipra_chain [matTrace_mul_cyclic _ _ _ _,trace_blockMetric_mul D (power A (m*h) i) m h,
    matTrace_mul_cyclic _ _ h h]

theorem sameBlockTraces.power_at (eq : Γ ⊢[PRAAx] sameBlockTraces A B m h (m*h))
    (hi : Γ ⊢[PRAAx] lt i (m*h)) :
    Γ ⊢[PRAAx] matEq (partialTrace (power A (m*h) i) m h)
      (partialTrace (power B (m*h) i) m h) h h := by
  ipra_rcases zero_or_succ i as z | pos with [eq,hi]
  · ipra_rw [z,power_zero A (m*h),power_zero B (m*h)] using [subst_matEq,subst_partialTrace,subst_power]
    exact matEq_refl _ _ _
  ipra_rw [pos] using [subst_matEq,subst_partialTrace,subst_power]
  exact sameBlockTraces.atIndex eq (le_of_lt (lt_congr pos (.eqRefl _) hi))

theorem sameBlockTraces.weighted (D : PTm n)
    (eq : Γ ⊢[PRAAx] sameBlockTraces A B m h (m*h)) :
    Γ ⊢[PRAAx] weightedPowers A B (blockMetric D m h) (m*h) (m*h) := by
  unfold weightedPowers
  ipra_enter [hi] with [eq] using [subst_sameBlockTraces,subst_matTrace,subst_matMul,subst_power,
    RationalStarAlgebraTraceForm.subst_blockMetric]
  ipra_scope j _ _ shifting [A,B,D,m,h]
  have e := sameBlockTraces.power_at eq hi
  exact ipra_chain [weighted_power D' A' m' h' j,
    matTrace_congr_matEq (matMul_congr_left D' h' h' h' e),
    ← weighted_power D' B' m' h' j]

theorem sameBlockTraces.pair (D j : PTm n) (hr : Γ ⊢[PRAAx] le one (m*h))
    (eq : Γ ⊢[PRAAx] sameBlockTraces A B m h (m*h)) :
    Γ ⊢[PRAAx] matTrace (matMul (partialTrace (power A (m*h) j) m h) D h h h) h ≐
      matTrace (matMul (partialTrace (power B (m*h) j) m h) D h h h) h := by
  let r := m*h
  let W := blockMetric D m h
  obtain ⟨y,reduced⟩ := common_power_reduction j hr (sameBlockTraces.rational eq (le_refl _))
  have w := sameBlockTraces.weighted D eq
  have e : Γ ⊢[PRAAx] weightedPowers A B W r (succ (pred r)) := by
    ipra_rw [← Common.pos_of_one_le hr] using [RationalMatrixHorner.subst_weightedPowers]
    exact w
  have a := weightedPowers.horner companionCoefficients y e
  dsimp only [r] at a
  ipra_rw [← Common.pos_of_one_le hr] at a using [subst_matTrace,subst_matMul,subst_scalarHorner]
  exact ipra_chain [← weighted_power D A m h j,
    matTrace_congr_matEq (matMul_congr_left W r r r reduced.andE₁),a,
    ← matTrace_congr_matEq (matMul_congr_left W r r r reduced.andE₂),
    weighted_power D B m h j]

theorem sameBlockTraces.extend (N : PTm n) (hr : Γ ⊢[PRAAx] le one (m*h))
    (eq : Γ ⊢[PRAAx] sameBlockTraces A B m h (m*h)) :
    Γ ⊢[PRAAx] sameBlockTraces A B m h N := by
  unfold sameBlockTraces
  ipra_enter [_hi] with [hr,eq] using [subst_sameBlockTraces,subst_matEq,subst_partialTrace,subst_power]
  apply matEq_of_trace_tests
  unfold traceTests
  ipra_enter [] with [hr,eq] using [subst_sameBlockTraces,subst_rationalEq,subst_matTrace,
    subst_matMul,subst_partialTrace,subst_power]
  exact rationalEq_of_eq (sameBlockTraces.pair (var 0) _ hr eq)

#print axioms weighted_power
#print axioms sameBlockTraces.power_at
#print axioms sameBlockTraces.weighted
#print axioms sameBlockTraces.pair
#print axioms sameBlockTraces.extend

end LeanProofs.IPRA.Analysis.RationalBlockTrace
