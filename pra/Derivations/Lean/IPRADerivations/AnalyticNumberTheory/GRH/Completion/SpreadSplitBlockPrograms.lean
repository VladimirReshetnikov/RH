import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitDetection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitBlockInverse

/-! Interleave the s places at every local index. A forbidden
entry maps past the end of the resulting word. The place,
matrix row and column can all be read from a valid digit. -/

set_option autoImplicit false
set_option maxHeartbeats 225000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadKrylov (cut cut_before cut_after subst_cut)
open SpreadDualVolume (upper dimension subst_upper subst_dimension)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def blockParams (r k s : PTm n) :=
  shapeData (dimension r k) s (upper r k*s) (pairT r k)

def blockDigits : PTm 3 :=
  let z := sndT (var 2)
  let b := sndT (sndT z)
  blockIndex (fstT b) (sndT b) (var 0) (var 1)*sndT (fstT z)+fstT (var 2)

def blockReader : PTm 2 :=
  let s := sndT (fstT (var 1))
  let b := sndT (sndT (var 1))
  pairT (rem (var 0) s) (blockEntry (fstT b) (sndT b) (quo (var 0) s))

ipra_subst blockParams

theorem block_digit (r k s l i j : PTm n) :
    Γ ⊢[PRAAx] inst3 blockDigits i j (pairT l (blockParams r k s)) ≐ blockIndex r k i j*s+l := by
  unfold blockParams shapeData
  ipra_eval [blockDigits,subst_blockIndex]

theorem block_reader (r k s t : PTm n) :
    Γ ⊢[PRAAx] inst2 blockReader t (blockParams r k s) ≐
      pairT (rem t s) (blockEntry r k (quo t s)) := by
  unfold blockParams shapeData
  ipra_eval [blockReader,subst_blockEntry]

theorem outside_block (r k s l i j : PTm n) (h : Γ ⊢[PRAAx] blockIndex r k i j ≐ upper r k) :
    Γ ⊢[PRAAx] le (upper r k*s) (inst3 blockDigits i j (pairT l (blockParams r k s))) := by
  ipra_rw [block_digit,h]
  exact le_add_right _ _

theorem blocks_triangular (r k s : PTm n) :
    Γ ⊢[PRAAx] triangular blockDigits (dimension r k) s (upper r k*s) (blockParams r k s) := by
  unfold triangular blankAt blankRow
  ipra_enter [hl,hi,e] using [subst_blockParams,subst_dimension,subst_upper]
  exact outside_block _ _ _ _ _ _ (index_below _ _ _ _ e)

#print axioms block_digit
#print axioms block_reader
#print axioms blocks_triangular

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
