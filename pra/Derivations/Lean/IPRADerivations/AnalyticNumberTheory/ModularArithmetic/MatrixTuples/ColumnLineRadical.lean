import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnKrylovRestriction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCyclicLine
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnProperLine

/-! # Unconditional cancellation of the marked packet on line radicals

Take the longest independent prefix of the Krylov columns of the
reversed product. The proper case cancels each label using a companion
basis on that span. For the full span the constant coefficient fibers
of the labels cancel instead. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal (degreeCode lowerCode)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size
open LeanProofs.IPRA.Analysis
open GaussianRationalPermutationSum (range_at)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero)
open RationalProjectedEnergy (cosetIndex cosetData)
open RationalSignedPairing (moved)
open PackedRectangle (cyclicColumns frameTest size)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N g i j C k : PTm n}

private theorem frame_of_full (hf : Γ ⊢[PRAAx] field p N)
    (hc : Γ ⊢[PRAAx] lt C (size p N N)) (a : Γ ⊢[PRAAx] maximalPrefix p N C k)
    (e : Γ ⊢[PRAAx] k ≐ N) :
    Γ ⊢[PRAAx] frameTest p N N C ≐ one := by
  ipra_rw [e] at a using [subst_maximalPrefix]
  exact frame_of_independent hf (le_refl _) hc a.andE₂.andE₁

theorem line_coset_zero (hf : Γ ⊢[PRAAx] field p N) (hn : Γ ⊢[PRAAx] le two N)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) :
    Γ ⊢[PRAAx] sum (moved leftRadical (tuplePacket degreeCode lowerCode)) (pw (pw p one) (monus N one))
      (pairT (leftData p N one g) (tupleData p N (canonicalData p N))) ≐ scalarZero := by
  have a := independentLength_spec (Γ := Γ) p N (cyclicColumns p N (tupleWord p N g))
  have r : Γ ⊢[PRAAx] lt (tupleWord p N g) (size p N N) := code_lt _ hf.andE₁ hf.andE₂.andE₁
  ipra_cases (lt_or_eq_of_le a.andE₁) as [proper,full] with [hf,hn,hg,a,r]
  · exact properLine_coset_zero hf hg (adapted_basis hf r (tupleWord_frame hf hg) a proper)
  exact cyclic_coset_zero hf hn hg (frame_of_full hf
    (PackedRectangle.cyclicColumns_lt _ _ (le_trans Common.one_le_two hf.andE₁)) a full)

theorem canonical_line_radical (hf : Γ ⊢[PRAAx] field p N) (hn : Γ ⊢[PRAAx] le two N)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p N one)) :
    let idx := cosetIndex radicalTupleAt (Tuple.permutation false)
    let x := cosetData i j (radicalData p N one) (Tuple.args p N one)
    Γ ⊢[PRAAx] sum (moved idx (tuplePacket degreeCode lowerCode)) (pw (pw p one) (monus N one))
      (pairT x (tupleData p N (canonicalData p N))) ≐ scalarZero := by
  have hg := range_at _ _ _ _ (Tuple.permutes_ranks hf.andE₁ hj).andE₁ hi
  have v := (canonical_labels hf.andE₂.andE₂ hf.andE₂.andE₁).andE₁
  exact (radical_rotate hf hf.andE₂.andE₁ hi hj v).eqTrans (line_coset_zero hf hn hg)

#print axioms line_coset_zero
#print axioms canonical_line_radical

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
