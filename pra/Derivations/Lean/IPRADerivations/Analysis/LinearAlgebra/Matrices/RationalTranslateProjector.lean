import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTraceRankEquality
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTupleTranslates
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularComplement

/-! # A sharp translate budget recovers the projector onto the translates

The rank upper bound is the reverse of the one supplied by the budget.
At equality, division of the table by its number of rows gives the
orthogonal projector used for the marked space. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.Analysis.RationalTranslatedRank

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianRationalSyntheticBounds (natCode natCode_multiply natCode_nonnegative)
open RationalArgmin (rationalLE_congr)
open RationalArithmetic (multiply_monotone)
open RationalDivision (rationalEq_refl multiply_rationalEq_congr reciprocal)
open RationalIdempotentBasis (rank span_of_rank_bound)
open RationalIndependentColumns (idempotent idempotent_congr)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matEq matEq_symm)
open RationalMatrixTraceAndProjectors (trace_constant)
open RationalTensorPower (span span_projector)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q c : PTm 2} {m u x a r d f : PTm n}

theorem normalized_translates (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] regular p q m u)
    (b : Γ ⊢[PRAAx] budget c m x a) (bound : Γ ⊢[PRAAx] le (rank (translates q c m u x) m) a) :
    let A := translates q c m u x
    Γ ⊢[PRAAx] matEq (scaleMat (reciprocal (natCode m)) A m m) (span A m m) m m := by
  refine span_of_rank_bound hm ((trace_constant (diagonal c x h)).eqTrans
    ((multiply_rationalEq_congr (rationalEq_refl _) b.andE₁).eqTrans (natCode_multiply _ _))) ?_ bound
  exact rationalLE_congr (energy c x h).eqSymm (natCode_multiply _ _)
    (multiply_monotone _ _ _ (natCode_nonnegative _) b.andE₂)

theorem normalized_tuple (hp : Γ ⊢[PRAAx] le two r) (b : Γ ⊢[PRAAx] budget c (Tuple.total r d f) x a)
    (bound : Γ ⊢[PRAAx] le (rank (tupleTable c r d f x) (Tuple.total r d f)) a) :
    let m := Tuple.total r d f
    let A := scaleMat (reciprocal (natCode m)) (tupleTable c r d f x) m m
    Γ ⊢[PRAAx] matEq A (part c r d f x) m m ⋏ idempotent A m := by
  have e := normalized_translates (Tuple.total_pos d f hp) (tuple_regular d f hp) b bound
  exact .andI e (idempotent_congr (matEq_symm e) (span_projector _ _ _).andE₁)

#print axioms normalized_translates
#print axioms normalized_tuple

end LeanProofs.IPRA.Analysis.RationalTranslatedRank
