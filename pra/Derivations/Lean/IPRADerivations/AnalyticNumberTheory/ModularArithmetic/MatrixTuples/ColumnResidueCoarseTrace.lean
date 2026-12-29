import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrincipalAverage
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleLift

/-! # An exact packed trace on the regular residue action

Use the normalized identity sum and sample at representatives.
Commutation ensures that the test preserves copied columns. A
trace on the entire coarse fibre then uses just the coarse reader. -/

set_option autoImplicit false
set_option maxHeartbeats 1670000
set_option maxRecDepth 29800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Primes (prime)
open PackedRectangle (signatureDepth signatureDepth_pos basisChange keyCount coarseIntegral
  coarseOperator deepLifts listedLiftArgs kernelWeight traceTable actionArgs commutingTest)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq)
open RationalProjectedEnergy (compressed_action_trace preserves)
open RationalTranslatedRank (tupleAction tupleTable tuple_preserves)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m X Y O : PTm n}

theorem residue_coarse_trace (a h : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (b : Γ ⊢[PRAAx] basisChange p m X Y)
    (op : let Q := pw p (signatureDepth a m h)
      let N := Tuple.total Q m one
      Γ ⊢[PRAAx] preserves tupleAction O N N (pairT N (Tuple.args Q m one))) :
    let Q := pw p (signatureDepth a m h)
    let N := Tuple.total Q m one
    Γ ⊢[PRAAx] coarseIntegral deepLifts (traceTable residueProgram) p m
      (keyCount p a m h) (listedLiftArgs p a m h)
      (actionArgs (kernelWeight p m a h) O N (pairT Q m)) X ≐
      RationalMatrixAverages.test (residueAction p m X) (coarseRead Q p m O) (Tuple.total p m one) := by
  intro Q N
  let d := Tuple.total p m one
  let C := tupleSample Q p m
  let J := principalAverage p m a h
  have hQ := le_trans hp.andE₁ (le_base_pw (signatureDepth_pos a m h))
  have act := residueProgram_multiplicative hQ hm
  have comm := residueProgram_commuting hQ hm op
  have tr := coarseOperator.translate (kernelWeight p m a h) hp b act
  have img := commutingTest.kernelImage comm (principalAverage.copy a h hp hm)
  have low := matMul_replace_right C d img
  have split := (principalAverage.split a h hp hm).andE₁
  have step := compressed_action_trace (matEq_symm split) (tupleCopy_lift a h hp hm b) low
  exact ipra_chain [coarseIntegral.trace _ _ _ _ _ _ _ _ _ _ _,
    matTrace_congr_matEq (matMul_congr_right O N N N tr),
    ← matTrace_congr_matEq (matMul_assoc O _ J N N N N),step]

theorem residue_table_trace (c : PTm 2) (a h z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (b : Γ ⊢[PRAAx] basisChange p m X Y) :
    let Q := pw p (signatureDepth a m h)
    let N := Tuple.total Q m one
    let O := tupleTable c Q m one z
    Γ ⊢[PRAAx] coarseIntegral deepLifts (traceTable residueProgram) p m
      (keyCount p a m h) (listedLiftArgs p a m h)
      (actionArgs (kernelWeight p m a h) O N (pairT Q m)) X ≐
      RationalMatrixAverages.test (residueAction p m X) (coarseRead Q p m O) (Tuple.total p m one) :=
  residue_coarse_trace a h hp hm b
    (tuple_preserves c m one z (le_trans hp.andE₁ (le_base_pw (signatureDepth_pos a m h))))

#print axioms residue_coarse_trace
#print axioms residue_table_trace

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
