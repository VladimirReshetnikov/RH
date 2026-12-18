import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalAction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryCharacter
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScaledCosetCancellation

/-! # Two-sided radical translates of the canonical packet

The remaining projection hypothesis concerns only the original tuple
table, independently of the block size or either translating matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal (degreeCode lowerCode)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalEq)
open RationalDivision (rationalEq_of_eq reciprocal subst_reciprocal)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero)
open RationalGreedySubspaceSelection (matSum)
open RationalIndependentColumns (idempotent subst_idempotent)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalNaturalScaling (nat_nonzero)
open RationalProjectedEnergy
  (cosetIndex cosetData scaled_coset_cancellation scaled_diagonal_cancellation
   sampled_action sampled_preserves sampled_diagonals)
open RationalSignedPairing (moved)
open RationalTranslatedRank (tupleTable subst_tupleTable tupleAction tuple_action tuple_preserves)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N b i j : PTm n}

def canonicalTable (p N : PTm n) :=
  tupleTable (tuplePacket degreeCode lowerCode) p N one (tupleData p N (canonicalData p N))

def normalization (p N : PTm n) :=
  let m := Tuple.total p N one
  idempotent (scaleMat (reciprocal (natCode m)) (canonicalTable p N) m m) m

ipra_subst canonicalTable [subst_tupleTable,subst_tupleData,subst_canonicalData]
ipra_subst normalization [subst_idempotent,subst_scaleMat,subst_reciprocal,subst_natCode,
  Tuple.subst_total,subst_canonicalTable]

theorem radical_annihilates (hf : Γ ⊢[PRAAx] field p N) (h : Γ ⊢[PRAAx] normalization p N)
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] lt b N) :
    let m := Tuple.total p N one
    let x := pairT (radicalData p N b) (pairT m (Tuple.args p N one))
    let S := matSum (moved radicalTupleAt tupleAction) (pw (pw p b) (monus N b)) x m
    Γ ⊢[PRAAx] RationalMatrixAlgebra.matEq
      (RationalMatrixAlgebra.matMul S (canonicalTable p N) m m m) (RationalBlockTriangular.zeroMat m m) m m := by
  have hom := radical_hom hf (le_of_lt hb)
  have hm := pw_one_le (pw_one_le (le_trans Common.one_le_two hf.andE₁) b) (monus N b)
  exact scaled_diagonal_cancellation hm (nat_nonzero _ (Tuple.total_pos N one hf.andE₁))
    (sampled_action (tuple_action N one hf.andE₁) hom)
    (sampled_preserves (tuple_preserves _ _ _ _ hf.andE₁) hom.andE₁) h
    (sampled_diagonals (canonical_diagonals hf) hom.andE₁) (rationalEq_of_eq (tuple_radical_zero hf hl hb))

theorem radical_coset_zero (hf : Γ ⊢[PRAAx] field p N) (h : Γ ⊢[PRAAx] normalization p N)
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] lt b N)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p N one)) :
    let idx := cosetIndex radicalTupleAt (Tuple.permutation false)
    let x := cosetData i j (radicalData p N b) (Tuple.args p N one)
    Γ ⊢[PRAAx] rationalEq (sum (moved idx (tuplePacket degreeCode lowerCode))
      (pw (pw p b) (monus N b)) (pairT x (tupleData p N (canonicalData p N)))) scalarZero := by
  have m := Tuple.total_pos N one hf.andE₁
  have hm := pw_one_le (pw_one_le (le_trans Common.one_le_two hf.andE₁) b) (monus N b)
  exact scaled_coset_cancellation m hm (nat_nonzero _ m) (tuple_action N one hf.andE₁)
    (tuple_preserves _ _ _ _ hf.andE₁) h (canonical_diagonals hf) (radical_hom hf (le_of_lt hb))
    (rationalEq_of_eq (tuple_radical_zero hf hl hb)) hi hj

#print axioms radical_annihilates
#print axioms radical_coset_zero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
