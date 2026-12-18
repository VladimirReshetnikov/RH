import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalCancellation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTranslateProjector
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTupleSpan

/-! # Cancellation on the marked column space

One upper bound for the dimension of the translate span suffices to
identify its orthogonal projector and deduce all radical cancellations.
The lower bound already follows from the two scalar packet tests. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (size)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal (degreeCode lowerCode)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (zeroMat)
open RationalDivision (reciprocal)
open RationalGreedySubspaceSelection (matSum)
open RationalIdempotentBasis (rank)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matEq matMul)
open RationalSignedPairing (moved)
open RationalTranslatedRank (part normalized_tuple tupleAction annihilate_part)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N b K : PTm n}

def canonicalPart (p N : PTm n) :=
  part (tuplePacket degreeCode lowerCode) p N one (tupleData p N (canonicalData p N))

ipra_subst canonicalPart [RationalTranslatedRank.subst_part,subst_tupleData,subst_canonicalData]

theorem normalization_of_rank (hf : Γ ⊢[PRAAx] field p N)
    (a : Γ ⊢[PRAAx] phi (size p N) ≐ N*K)
    (h : Γ ⊢[PRAAx] le (rank (canonicalTable p N) (Tuple.total p N one)) (mass p N K)) :
    let m := Tuple.total p N one
    Γ ⊢[PRAAx] matEq (scaleMat (reciprocal (natCode m)) (canonicalTable p N) m m)
      (canonicalPart p N) m m ⋏ normalization p N :=
  normalized_tuple hf.andE₁ (tuple_budget hf (canonical_labels hf.andE₂.andE₂ hf.andE₂.andE₁) a) h

theorem radical_projector_zero (hf : Γ ⊢[PRAAx] field p N) (h : Γ ⊢[PRAAx] normalization p N)
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] lt b N) :
    let m := Tuple.total p N one
    let x := pairT (radicalData p N b) (pairT m (Tuple.args p N one))
    let S := matSum (moved radicalTupleAt tupleAction) (pw (pw p b) (monus N b)) x m
    Γ ⊢[PRAAx] matEq (matMul S (canonicalPart p N) m m m) (zeroMat m m) m m :=
  annihilate_part (radical_annihilates hf h hl hb)

theorem radical_projector_of_rank (hf : Γ ⊢[PRAAx] field p N)
    (a : Γ ⊢[PRAAx] phi (size p N) ≐ N*K)
    (h : Γ ⊢[PRAAx] le (rank (canonicalTable p N) (Tuple.total p N one)) (mass p N K))
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] lt b N) :
    let m := Tuple.total p N one
    let x := pairT (radicalData p N b) (pairT m (Tuple.args p N one))
    let S := matSum (moved radicalTupleAt tupleAction) (pw (pw p b) (monus N b)) x m
    Γ ⊢[PRAAx] matEq (matMul S (canonicalPart p N) m m m) (zeroMat m m) m m :=
  radical_projector_zero hf (normalization_of_rank hf a h).andE₂ hl hb

#print axioms normalization_of_rank
#print axioms radical_projector_zero
#print axioms radical_projector_of_rank

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
