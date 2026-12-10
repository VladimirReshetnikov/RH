import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SplitLogDerivScheduled
import IPRADerivations.Core.CongruenceTactic

/-!
# The root sum of a concatenated list

`GaussianRationalRootLogDerivative.rootSum R N z = Σ_{i<N} 1/(z − R_i)` reads the entries of one list.
The rational model of the continued transform (`ReferenceModelAlgebra.referenceModel`,
`WeightedContourNode.chartModel`) takes ONE list for the untwisted side and ONE for the twisted
side, whereas the splits of the `L`-function tables return one root list per character. This module
proves that the root sum is additive under concatenation
(`Foundations.SequenceComposition.append`, `fold`):

* `root_sum_append`: `rootSum (append A B) (length (append A B)) z
    ≐ rootSum A (length A) z + rootSum B (length B) z`;
* `blockSumBody inner`: the two-variable body whose value at the index `j` and the datum
  `((outer, x), z)` is the root sum at `z` of the block `block inner outer x j = inner(outer_j, x)`
  (`block_sum_at`);
* `root_sum_fold`: for the concatenation `fold inner outer x j` of the blocks `0, …, j − 1`,

      `rootSum (fold inner outer x j) (length (fold inner outer x j)) z
          ≐ Σ_{i<j} rootSum (block inner outer x i) (length (block inner outer x i)) z`

  (the right side is `sum (blockSumBody inner) j ((outer, x), z)`).

All statements are equations between terms, for arbitrary terms in an arbitrary context; no
hypothesis is used. Not proved here: nothing is said about the entries of the lists (the reciprocal
`1/(z − R_i)` is the total program `reciprocal`, so the equations also hold at a root).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FarRightConcat

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length empty empty_length append
  subst_append append_length append_left append_right add_lt_left entry_congr block subst_block fold
  subst_fold fold_zero fold_succ)
open GaussianRationalHorner (qadd qzero)
open GaussianRationalMetric (qsub)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalSumSegments (partialSum segment subst_segment segment_lookup entriesEqual
  prefix_entries_congr prefix_split)
open GaussianRationalFiniteSum (sum subst_sum sum_index_congr)
open GaussianRationalRootLogDerivative (rootBody rootSum subst_rootSum term_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Congruence -/

theorem root_sum_congr {R R' N N' z z' : PTm n} (hR : Γ ⊢[PRAAx] R ≐ R')
    (hN : Γ ⊢[PRAAx] N ≐ N') (hz : Γ ⊢[PRAAx] z ≐ z') :
    Γ ⊢[PRAAx] rootSum R N z ≐ rootSum R' N' z' := by
  ipra_congr (rootSum (var 0) (var 1) (var 2) : PTm 3) with [hR, hN, hz]

private theorem term_congr {z r r' : PTm n} (h : Γ ⊢[PRAAx] r ≐ r') :
    Γ ⊢[PRAAx] reciprocal (qsub z r) ≐ reciprocal (qsub z r') := by
  ipra_congr (reciprocal (qsub (var 0) (var 1)) : PTm 2) with [.eqRefl z, h]

/-! ### Two lists -/

/-- The entry `i < length A` of the summand list of `append A B` is that of `A`. -/
theorem left_entry (A B z i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length A)) :
    Γ ⊢[PRAAx] entry (sequence rootBody (length A+length B) (pairT (append A B) z)) i ≐
      entry (sequence rootBody (length A) (pairT A z)) i :=
  (sequence_decode rootBody (lt_of_lt_of_le hi (le_add_right _ _))).eqTrans
    ((term_at (append A B) z i).eqTrans ((term_congr (append_left hi)).eqTrans
      ((term_at A z i).eqSymm.eqTrans (sequence_decode rootBody hi).eqSymm)))

/-- The entry `length A + i`, `i < length B`, of the summand list of `append A B` is the entry `i`
of that of `B`. -/
theorem right_entry (A B z i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length B)) :
    Γ ⊢[PRAAx]
      entry (segment (sequence rootBody (length A+length B) (pairT (append A B) z)) (length A)
        (length B)) i ≐ entry (sequence rootBody (length B) (pairT B z)) i :=
  (segment_lookup _ (length A) (length B) i hi).eqTrans
    ((sequence_decode rootBody (add_lt_left (length A) hi)).eqTrans
      ((term_at (append A B) z (length A+i)).eqTrans ((term_congr (append_right hi)).eqTrans
        ((term_at B z i).eqSymm.eqTrans (sequence_decode rootBody hi).eqSymm))))

/-- **The root sum of two concatenated lists is the sum of their root sums.** -/
theorem root_sum_append (A B z : PTm n) :
    Γ ⊢[PRAAx] rootSum (append A B) (length (append A B)) z ≐
      qadd (rootSum A (length A) z) (rootSum B (length B) z) :=
  (sum_index_congr rootBody (append_length A B) (.eqRefl (pairT (append A B) z))).eqTrans
    ((prefix_split (sequence rootBody (length A+length B) (pairT (append A B) z)) (length A)
        (length B) (length B) (le_refl _)).eqTrans
      (qadd_congr
        (prefix_entries_congr _ _ (length A) (length A)
          (by unfold entriesEqual; ipra_enter [hi]; exact left_entry _ _ _ (var 0) hi) (le_refl _))
        (prefix_entries_congr _ _ (length B) (length B)
          (by unfold entriesEqual; ipra_enter [hi]; exact right_entry _ _ _ (var 0) hi) (le_refl _))))

/-! ### A family of lists -/

/-- At the index `var 0` and the datum `var 1 = ((outer, x), z)`: the root sum at `z` of the block
`inner(outer_j, x)`. -/
def blockSumBody (inner : PR 2) : PTm 2 :=
  rootSum (block inner (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0))
    (length (block inner (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0))) (sndT (var 1))

/-- The datum of `blockSumBody`. -/
def blockData (outer x z : PTm n) : PTm n := pairT (pairT outer x) z

ipra_subst blockData

theorem block_congr (inner : PR 2) {outer outer' x x' j j' : PTm n}
    (ho : Γ ⊢[PRAAx] outer ≐ outer') (hx : Γ ⊢[PRAAx] x ≐ x') (hj : Γ ⊢[PRAAx] j ≐ j') :
    Γ ⊢[PRAAx] block inner outer x j ≐ block inner outer' x' j' :=
  congrAp2 inner (entry_congr ho hj) hx

theorem block_sum_at (inner : PR 2) (outer x z j : PTm n) :
    Γ ⊢[PRAAx] inst2 (blockSumBody inner) j (blockData outer x z) ≐
      rootSum (block inner outer x j) (length (block inner outer x j)) z := by
  let y := blockData outer x z
  have eb : Γ ⊢[PRAAx] block inner (fstT (fstT y)) (sndT (fstT y)) j ≐ block inner outer x j :=
    block_congr inner ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
      ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)) (.eqRefl j)
  change Γ ⊢[PRAAx] Syn.subst ![j, y] (blockSumBody inner) ≐ _
  simp only [blockSumBody, subst_rootSum, subst_block, subst_length, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact root_sum_congr eb (congrFst eb) (snd_pair _ _)

/-- **The root sum of a concatenated family is the sum of the root sums of its blocks.** -/
theorem root_sum_fold (inner : PR 2) (outer x z j : PTm n) :
    Γ ⊢[PRAAx] rootSum (fold inner outer x j) (length (fold inner outer x j)) z ≐
      sum (blockSumBody inner) j (blockData outer x z) := by
  ipra_qfind_at j with
    (rootSum (fold inner (Syn.shift outer) (Syn.shift x) (var 0))
        (length (fold inner (Syn.shift outer) (Syn.shift x) (var 0))) (Syn.shift z) ≐
      sum (blockSumBody inner) (var 0) (blockData (Syn.shift outer) (Syn.shift x) (Syn.shift z)))
  · exact (root_sum_congr (fold_zero inner outer x)
        ((congrFst (fold_zero inner outer x)).eqTrans empty_length) (.eqRefl z)).eqTrans
      ((GaussianRationalFiniteSum.sum_zero rootBody (pairT empty z)).eqTrans
        (GaussianRationalFiniteSum.sum_zero (blockSumBody inner) _).eqSymm)
  · exact (root_sum_congr (fold_succ inner _ _ (var 0))
        (congrFst (fold_succ inner _ _ (var 0))) (.eqRefl _)).eqTrans
      ((root_sum_append (fold inner _ _ (var 0)) (block inner _ _ (var 0)) _).eqTrans
        ((qadd_congr Prf.hyp0 (block_sum_at inner _ _ _ (var 0)).eqSymm).eqTrans
          (GaussianRationalFiniteSum.sum_succ (blockSumBody inner) (var 0) _).eqSymm))

#print axioms root_sum_append
#print axioms root_sum_fold

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FarRightConcat
