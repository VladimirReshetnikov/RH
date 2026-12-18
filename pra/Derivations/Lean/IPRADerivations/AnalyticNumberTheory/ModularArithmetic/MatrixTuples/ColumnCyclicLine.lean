import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKrylovLine
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCompanionCoset

/-! # Two-sided cancellation when the reversed product has a cyclic first vector -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal (degreeCode lowerCode)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Analysis
open GaussianRationalPermutationSum (range_at)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero)
open RationalProjectedEnergy (cosetIndex cosetData)
open RationalSignedPairing (moved)
open PackedRectangle (cyclicColumns frameTest line_basis)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N g X i j : PTm n}

theorem cyclic_coset_zero (hf : Γ ⊢[PRAAx] field p N) (hn : Γ ⊢[PRAAx] le two N)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one))
    (a : Γ ⊢[PRAAx] frameTest p N N (cyclicColumns p N (tupleWord p N g)) ≐ one) :
    Γ ⊢[PRAAx] sum (moved leftRadical (tuplePacket degreeCode lowerCode)) (pw (pw p one) (monus N one))
      (pairT (leftData p N one g) (tupleData p N (canonicalData p N))) ≐ scalarZero :=
  companion_coset_zero hf hn hg (line_basis hf.andE₁ hf.andE₂.andE₁
    (code_lt _ hf.andE₁ hf.andE₂.andE₁) (tupleWord_frame hf hg) a)

theorem canonical_cyclic_radical (hf : Γ ⊢[PRAAx] field p N) (hn : Γ ⊢[PRAAx] le two N)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p N one))
    (a : Γ ⊢[PRAAx] frameTest p N N (cyclicColumns p N (tupleWord p N
      (inst2 (Tuple.permutation false) i (pairT j (Tuple.args p N one))))) ≐ one) :
    let idx := cosetIndex radicalTupleAt (Tuple.permutation false)
    let x := cosetData i j (radicalData p N one) (Tuple.args p N one)
    Γ ⊢[PRAAx] sum (moved idx (tuplePacket degreeCode lowerCode)) (pw (pw p one) (monus N one))
      (pairT x (tupleData p N (canonicalData p N))) ≐ scalarZero := by
  have hg := range_at _ _ _ _ (Tuple.permutes_ranks hf.andE₁ hj).andE₁ hi
  have v := (canonical_labels hf.andE₂.andE₂ hf.andE₂.andE₁).andE₁
  exact (radical_rotate hf hf.andE₂.andE₁ hi hj v).eqTrans (cyclic_coset_zero hf hn hg a)

#print axioms canonical_cyclic_radical

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
