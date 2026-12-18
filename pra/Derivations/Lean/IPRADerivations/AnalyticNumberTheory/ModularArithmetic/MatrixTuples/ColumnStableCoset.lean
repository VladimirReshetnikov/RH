import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnParabolicCoset
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnStableDecomposition
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryLabels

/-! # Cancellation from stability of the leading coordinate subspace

Only the columns of the reversed product need testing. Its diagonal
blocks and the inverse used for reindexing are computed internally. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal (degreeCode lowerCode)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Analysis
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero)
open RationalProjectedEnergy (cosetIndex cosetData)
open RationalSignedPairing (moved)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N m i j z : PTm n} {D W : PTm 2}

theorem stable_two_sided (hf : Γ ⊢[PRAAx] field p N)
    (hl : Γ ⊢[PRAAx] le one m) (hm : Γ ⊢[PRAAx] lt m N)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p N one))
    (h : Γ ⊢[PRAAx] stable p N (Tuple.code p N one
      (inst2 (Tuple.permutation false) i (pairT j (Tuple.args p N one)))) m)
    (v : Γ ⊢[PRAAx] components D W p N z) :
    let idx := cosetIndex radicalTupleAt (Tuple.permutation false)
    let x := cosetData i j (radicalData p N m) (Tuple.args p N one)
    Γ ⊢[PRAAx] sum (moved idx (tuplePacket D W)) (pw (pw p m) (monus N m))
      (pairT x (tupleData p N z)) ≐ scalarZero := by
  have a := stable_triangular hf.andE₁ hf.andE₂.andE₁ (le_of_lt hm) h
  exact parabolic_two_sided hf hl hm a.andE₁ a.andE₂.andE₁ hi hj a.andE₂.andE₂ v

theorem canonical_stable_radical (hf : Γ ⊢[PRAAx] field p N)
    (hl : Γ ⊢[PRAAx] le one m) (hm : Γ ⊢[PRAAx] lt m N)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p N one))
    (h : Γ ⊢[PRAAx] stable p N (Tuple.code p N one
      (inst2 (Tuple.permutation false) i (pairT j (Tuple.args p N one)))) m) :
    let idx := cosetIndex radicalTupleAt (Tuple.permutation false)
    let x := cosetData i j (radicalData p N m) (Tuple.args p N one)
    Γ ⊢[PRAAx] sum (moved idx (tuplePacket degreeCode lowerCode)) (pw (pw p m) (monus N m))
      (pairT x (tupleData p N (canonicalData p N))) ≐ scalarZero :=
  stable_two_sided hf hl hm hi hj h (canonical_labels hf.andE₂.andE₂ hf.andE₂.andE₁).andE₁

#print axioms stable_two_sided
#print axioms canonical_stable_radical

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
