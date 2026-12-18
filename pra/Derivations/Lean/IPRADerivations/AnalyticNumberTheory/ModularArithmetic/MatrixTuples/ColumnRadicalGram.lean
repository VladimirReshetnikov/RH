import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalProjector
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGramCancellation

/-! # A Gram factorization suffices for the marked radical conditions

The number of columns of the factor is unrestricted. Neither its rank
nor idempotence of the normalized tuple table enters this criterion. -/

set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal (degreeCode lowerCode)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Analysis
open GaussianRationalRowIndependence (transpose)
open RationalArgmin (rationalEq)
open RationalBlockTriangular (zeroMat)
open RationalDivision (rationalEq_of_eq)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero)
open RationalGreedySubspaceSelection (matSum)
open RationalMatrixAlgebra (matEq matMul)
open RationalProjectedEnergy (cosetIndex cosetData gram_coset_cancellation gram_diagonal_cancellation
  sampled_action sampled_isometries sampled_diagonals)
open RationalSignedPairing (moved)
open RationalTranslatedRank (tupleAction tuple_action tuple_preserves tuple_isometries annihilate_part)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N b i j V k : PTm n}

theorem radical_projector_of_gram (hf : Γ ⊢[PRAAx] field p N)
    (gram : Γ ⊢[PRAAx] matEq (matMul V (transpose V (Tuple.total p N one) k)
      (Tuple.total p N one) k (Tuple.total p N one)) (canonicalTable p N)
      (Tuple.total p N one) (Tuple.total p N one))
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] lt b N) :
    let m := Tuple.total p N one
    let x := pairT (radicalData p N b) (pairT m (Tuple.args p N one))
    let S := matSum (moved radicalTupleAt tupleAction) (pw (pw p b) (monus N b)) x m
    Γ ⊢[PRAAx] matEq (matMul S (canonicalPart p N) m m m) (zeroMat m m) m m := by
  have hom := radical_hom hf (le_of_lt hb)
  exact annihilate_part (gram_diagonal_cancellation (sampled_action (tuple_action N one hf.andE₁) hom)
    (sampled_isometries (tuple_isometries N one hf.andE₁) hom.andE₁) gram
    (sampled_diagonals (canonical_diagonals hf) hom.andE₁) (rationalEq_of_eq (tuple_radical_zero hf hl hb)))

theorem radical_coset_of_gram (hf : Γ ⊢[PRAAx] field p N)
    (gram : Γ ⊢[PRAAx] matEq (matMul V (transpose V (Tuple.total p N one) k)
      (Tuple.total p N one) k (Tuple.total p N one)) (canonicalTable p N)
      (Tuple.total p N one) (Tuple.total p N one))
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] lt b N)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p N one)) :
    let idx := cosetIndex radicalTupleAt (Tuple.permutation false)
    let x := cosetData i j (radicalData p N b) (Tuple.args p N one)
    Γ ⊢[PRAAx] rationalEq (sum (moved idx (tuplePacket degreeCode lowerCode))
      (pw (pw p b) (monus N b)) (pairT x (tupleData p N (canonicalData p N)))) scalarZero :=
  gram_coset_cancellation (Tuple.total_pos N one hf.andE₁) (tuple_action N one hf.andE₁)
    (tuple_preserves _ _ _ _ hf.andE₁) (tuple_isometries N one hf.andE₁) gram
    (canonical_diagonals hf) (radical_hom hf (le_of_lt hb))
    (rationalEq_of_eq (tuple_radical_zero hf hl hb)) hi hj

#print axioms radical_projector_of_gram
#print axioms radical_coset_of_gram

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
