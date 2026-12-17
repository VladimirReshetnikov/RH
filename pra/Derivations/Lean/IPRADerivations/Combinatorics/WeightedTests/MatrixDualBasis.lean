import IPRADerivations.Combinatorics.WeightedTests.SpreadCoordinateTranspose
import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueSeparation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalFiberInverse

/-! # The inverse transpose on packed vectors from basis preimages

For a matrix R over the residues mod q, let the i-th row of S be
any solution of R x = eᵢ. Then S is a left inverse of the transpose
on packed inputs. Finiteness makes it a right inverse as well.
Primality of q is unnecessary. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum (boundedRange inverseLaw)
open LeanProofs.IPRA.Analysis.RationalPermutationSum (right_of_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {R S : PTm 2} {q d z v : PTm n}

def basisPreimages (R S : PTm 2) (q d z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    matVec R (Syn.shift q) (Syn.shift d) (inst2 S (var 0) (Syn.shift z)) (Syn.shift z) ≐
      pw (Syn.shift q) (var 0))

ipra_subst basisPreimages [Syn.shift_subst,Syn.subst_shift,subst_matVec,subst_inst2,pw]

theorem dual_left (hq : Γ ⊢[PRAAx] le two q)
    (solve : Γ ⊢[PRAAx] basisPreimages R S q d z) (hv : Γ ⊢[PRAAx] lt v (pw q d)) :
    Γ ⊢[PRAAx] matVec S q d (matVec (transpose R) q d v (pairT q (pairT d z))) z ≐ v := by
  have pos := le_trans Common.one_le_two hq
  refine digit_ext pos (matVec_lt _ _ _ _ pos) hv ?_
  ipra_enter [hi] with [hq,pos] using [subst_digit,subst_matVec,subst_pairT]
  have e := solve.allOpen.wk.impE hi
  refine (matVec_at S _ _ pos hi).eqTrans
    ((dot_transpose R _ _ _ _ pos).eqSymm.eqTrans ?_)
  ipra_rw [e] using [rem,subst_dot]
  exact (congrAp2 remF ((dot_comm _ _ _ _).eqTrans (dot_basis _ hq hi)) (.eqRefl _)).eqTrans
    (Division.rem_idempotent (Common.pos_of_one_le pos))

def packedMap (R : PTm 2) : PTm 2 :=
  let w := var 1
  matVec R (fstT w) (fstT (sndT w)) (var 0) (sndT (sndT w))

theorem packed_at (R : PTm 2) (q d z v : PTm n) :
    Γ ⊢[PRAAx] inst2 (packedMap R) v (pairT q (pairT d z)) ≐ matVec R q d v z := by
  ipra_eval [packedMap,subst_matVec]

theorem packed_range (R : PTm 2) (d z : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] boundedRange (packedMap R) (pw q d) (pairT q (pairT d z)) := by
  unfold boundedRange
  ipra_enter [_hv] with [hq] using [subst_inst2,subst_pairT,pw]
  exact lt_congr (packed_at R _ _ _ _).eqSymm (.eqRefl _) (matVec_lt _ _ _ _ hq)

private def transposedMap (R : PTm 2) : PTm 2 :=
  let w := var 1
  matVec (transpose R) (fstT w) (fstT (sndT w)) (var 0) w

private theorem transposed_at (R : PTm 2) (q d z v : PTm n) :
    Γ ⊢[PRAAx] inst2 (transposedMap R) v (pairT q (pairT d z)) ≐
      matVec (transpose R) q d v (pairT q (pairT d z)) := by
  ipra_eval [transposedMap,subst_matVec]

theorem dual_right (hq : Γ ⊢[PRAAx] le two q)
    (solve : Γ ⊢[PRAAx] basisPreimages R S q d z) (hv : Γ ⊢[PRAAx] lt v (pw q d)) :
    Γ ⊢[PRAAx] matVec (transpose R) q d (matVec S q d v z) (pairT q (pairT d z)) ≐ v := by
  let x := pairT q (pairT d z)
  have range : Γ ⊢[PRAAx] boundedRange (transposedMap R) (pw q d) x := by
    unfold boundedRange x
    ipra_enter [_hi] with [hq] using [subst_inst2,subst_pairT,pw]
    exact lt_congr (transposed_at R _ _ _ _).eqSymm (.eqRefl _)
      (matVec_lt _ _ _ _ (le_trans Common.one_le_two hq))
  have left : Γ ⊢[PRAAx] inverseLaw (transposedMap R) (packedMap S) (pw q d) x := by
    unfold inverseLaw x
    ipra_enter [hi] with [hq,solve] using [subst_inst2,subst_pairT,pw,subst_basisPreimages]
    ipra_rw [transposed_at R _ _ _ _,packed_at S _ _ _ _] using [subst_inst2]
    exact dual_left hq solve hi
  have back := (right_of_left range left hv).andE₂
  unfold x at back
  ipra_rw [packed_at S _ _ _ _,transposed_at R _ _ _ _] at back using [subst_inst2]
  exact back

#print axioms dual_left
#print axioms dual_right

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot
