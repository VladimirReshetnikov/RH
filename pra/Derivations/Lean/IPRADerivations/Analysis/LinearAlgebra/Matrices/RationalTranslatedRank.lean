import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTraceRankBound
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDiagonalCharacter
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalDotBound
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPermutationSum

/-! # Rank of a table of translates of a rational function

Each row is a permutation of the same list and reads its first value
on the diagonal. The value at zero and the sum of squares of that
single list suffice to bound the rank. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.Analysis.RationalTranslatedRank

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalPermutationSum (range_at inverse_at)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRationalSyntheticBounds (natCode natCode_multiply natCode_nonnegative subst_natCode)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq subst_rationalEq rationalLE rationalLE_congr)
open RationalArithmetic (multiply multiply_monotone subst_multiply)
open RationalDivision (rationalEq_of_eq rationalEq_trans multiply_rationalEq_congr rationalEq_refl)
open RationalIdempotentBasis (rank rank_of_energy)
open RationalMatrixAlgebra (matMul subst_matMul)
open RationalMatrixTraceAndProjectors (matTrace constantDiagonal trace_constant)
open RationalPermutationSum (permutes reindexes sum_eq subst_permutes)
open RationalSignedPairing (squares subst_squares)
open RationalStarAlgebraTraceForm (inst2_matMulSumBody matMul_cell_eq_ratSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p q c : PTm 2} {m u x i j a : PTm n}

def regular (p q : PTm 2) (m u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    permutes p q (Syn.shift m) (pairT (var 0) (Syn.shift u)) ⋏
    inst2 q (var 0) (pairT (var 0) (Syn.shift u)) ≐ zero)

private def body (q c : PTm 2) : PTm 3 :=
  inst2 c (inst2 q (var 1) (pairT (var 0) (fstT (var 2)))) (sndT (var 2))

def translates (q c : PTm 2) (m u x : PTm n) := table (body q c) m m (pairT u x)

def budget (c : PTm 2) (m x a : PTm n) :=
  rationalEq (inst2 c zero x) (natCode a) ⋏ rationalLE (squares c m x) (natCode (m*a))

ipra_subst regular [Syn.shift_subst,Syn.subst_shift,subst_permutes,subst_inst2]
ipra_subst translates [subst_table]
ipra_subst budget [subst_rationalEq,subst_inst2,subst_squares,subst_natCode,RationalArgmin.subst_rationalLE]

theorem regular_at (h : Γ ⊢[PRAAx] regular p q m u) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] permutes p q m (pairT i u) ⋏ inst2 q i (pairT i u) ≐ zero := by
  ipra_elim h at i with [hi] using [regular,subst_inst2,subst_permutes]

theorem translates_at (q c : PTm 2) (u x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (translates q c m u x) i j ≐ inst2 c (inst2 q j (pairT i u)) x := by
  refine (table_lookup (body q c) _ _ _ _ _ hi hj).eqTrans ?_
  simp only [body,subst_inst2,subst_pairT,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  ipra_rw [fst_pair,snd_pair] using [subst_inst2]

theorem diagonal (c : PTm 2) (x : PTm n) (h : Γ ⊢[PRAAx] regular p q m u) :
    Γ ⊢[PRAAx] constantDiagonal (translates q c m u x) m (inst2 c zero x) := by
  unfold constantDiagonal
  ipra_enter [hi] with [h] using [subst_regular,subst_inst2,subst_rationalEq,subst_cell,subst_translates]
  exact rationalEq_of_eq ((translates_at q c _ _ hi hi).eqTrans
    (congrInst2 c (regular_at h hi).andE₂ (.eqRefl _)))

theorem energy_at (c : PTm 2) (x : PTm n) (h : Γ ⊢[PRAAx] regular p q m u)
    (hi : Γ ⊢[PRAAx] lt i m) :
    let A := translates q c m u x
    Γ ⊢[PRAAx] rationalEq (cell (matMul A (transpose A m m) m m m) i i) (squares c m x) := by
  intro A
  have perm := (regular_at h hi).andE₁
  refine rationalEq_trans (matMul_cell_eq_ratSum _ _ _ _ _ _ _ hi hi) (rationalEq_of_eq ?_)
  refine sum_eq perm ?_
  unfold reindexes
  ipra_enter [hj] with [hi,perm] using [A,subst_translates,subst_transpose,subst_permutes,subst_inst2]
  have bound := range_at _ _ _ _ perm.andE₁ hj
  have undo := inverse_at _ _ _ _ _ perm.andE₂.andE₂.andE₁ hj
  have val := (translates_at q c _ (Syn.shift x) hi bound).eqTrans (congrInst2 c undo (.eqRefl _))
  refine (inst2_matMulSumBody _ _ _ _ _).eqTrans ?_
  unfold inst2
  rw [subst_multiply]
  exact multiply_congr val ((transpose_lookup _ _ _ _ _ bound hi).eqTrans val)

theorem energy (c : PTm 2) (x : PTm n) (h : Γ ⊢[PRAAx] regular p q m u) :
    let A := translates q c m u x
    Γ ⊢[PRAAx] matTrace (matMul A (transpose A m m) m m m) m ≐
      multiply (natCode m) (squares c m x) := by
  dsimp only
  apply trace_constant
  unfold constantDiagonal
  ipra_enter [hi] with [h] using [subst_regular,subst_translates,subst_transpose,subst_matMul,
    subst_squares,subst_cell,subst_rationalEq]
  exact energy_at c _ h hi

theorem rank_bound (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] regular p q m u)
    (b : Γ ⊢[PRAAx] budget c m x a) :
    Γ ⊢[PRAAx] le a (rank (translates q c m u x) m) := by
  refine rank_of_energy hm ((trace_constant (diagonal c x h)).eqTrans
    ((multiply_rationalEq_congr (rationalEq_refl _) b.andE₁).eqTrans (natCode_multiply _ _))) ?_
  exact rationalLE_congr (energy c x h).eqSymm (natCode_multiply _ _)
    (multiply_monotone _ _ _ (natCode_nonnegative _) b.andE₂)

#print axioms diagonal
#print axioms energy
#print axioms rank_bound

end LeanProofs.IPRA.Analysis.RationalTranslatedRank
