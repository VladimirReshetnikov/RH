import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPurePermutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTaggedLabels
import IPRADerivations.Foundations.RadixBlocks

/-! # Tables for independent rotations of the copies in each block

For each axis, compute its entire permutation and the residue label
directly from the indices. Its t-th iterate adds t modulo the radix.
In particular every orbit has the full period. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Analysis.RationalBlockProjection

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (range range_at distinct)
open LeanProofs.IPRA.Foundations.RadixRotation

variable {n : ℕ} {Γ : List (Fm PTm n)} {d f i k B j z : PTm n}

private def moveBody : PTm 2 :=
  rotate (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) one (var 0)

private def coordBody : PTm 2 :=
  label (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

def move (d f B i : PTm n) := sequence moveBody (pw d f * B) (pairT d (pairT f i))
def coord (d f B i : PTm n) := sequence coordBody (pw d f * B) (pairT d (pairT f i))

ipra_subst move
ipra_subst coord

theorem move_at (i : PTm n) (hj : Γ ⊢[PRAAx] lt j (pw d f * B)) :
    Γ ⊢[PRAAx] entry (move d f B i) j ≐ rotate d f i one j := by
  refine (sequence_decode moveBody hj).eqTrans ?_
  ipra_eval [moveBody,subst_rotate]

theorem coord_at (i : PTm n) (hj : Γ ⊢[PRAAx] lt j (pw d f * B)) :
    Γ ⊢[PRAAx] entry (coord d f B i) j ≐ label d f i j := by
  refine (sequence_decode coordBody hj).eqTrans ?_
  ipra_eval [coordBody,subst_label]

theorem move_lt (i : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hj : Γ ⊢[PRAAx] lt j (pw d f * B)) :
    Γ ⊢[PRAAx] lt (entry (move d f B i) j) (pw d f * B) :=
  lt_congr (move_at i hj).eqSymm (.eqRefl _) (rotate_lt i one hd hj)

theorem move_range (f B i : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] range (move d f B i) (pw d f * B) := by
  unfold range
  ipra_enter [hj] with [hd] using [subst_move,subst_entry]
  exact move_lt _ hd hj

theorem move_quotient (i : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hj : Γ ⊢[PRAAx] lt j (pw d f * B)) :
    Γ ⊢[PRAAx] quo (entry (move d f B i) j) (pw d f) ≐ quo j (pw d f) :=
  (congrAp2 quoF (move_at i hj) (.eqRefl _)).eqTrans (rotate_parts f i one j hd).andE₁

theorem move_destination (t : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] lt i f) (hj : Γ ⊢[PRAAx] lt j (pw d f * B)) :
    Γ ⊢[PRAAx] destination (move d f B i) j t ≐ rotate d f i t j := by
  ipra_induct t using [subst_destination,subst_move,subst_rotate]
  · exact (destination_zero _ _).eqTrans (rotate_zero j hd hi).eqSymm
  · ipra_step [ih] with [hi,hj,hd] using [subst_destination,subst_move,subst_rotate]
    ipra_scope u sh Δ shifting [i]
    ipra_rw [destination_succ,ih,move_at i' (rotate_lt i' u hd hj)] using [subst_entry,subst_rotate]
    exact rotate_succ _ _ hd hi

theorem move_closes (B : PTm n) (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] closes (move d f B i) (pw d f * B) d := by
  unfold closes
  ipra_enter [hj] with [hd,hi] using [subst_destination,subst_move]
  exact (move_destination _ hd hi hj).eqTrans (rotate_period _ hd hi)

theorem move_distinct (B z : PTm n) (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] distinct (move (succ z) f B i) (pw (succ z) f * B) :=
  distinct_of_closes (move_closes B (Common.one_le_succ z) hi)

theorem move_labels (B : PTm n) (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] cyclicLabels (coord d f B i) (move d f B i) (pw d f * B) d := by
  unfold cyclicLabels
  ipra_enter [hj] with [hd,hi] using [subst_entry,subst_coord,subst_move,rem]
  ipra_scope j sh Δ shifting [f,i]
  refine .andI (lt_congr (coord_at i' hj).eqSymm (.eqRefl _) (label_lt f' i' j hd)) ?_
  ipra_rw [coord_at i' (move_lt i' hd hj),move_at i' hj,coord_at i' hj] using [subst_label,rem]
  exact label_rotate j hd hi

theorem moves_commute (B : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] lt i f) (hk : Γ ⊢[PRAAx] lt k i) :
    Γ ⊢[PRAAx] commuteTags (move d f B i) (move d f B k) (pw d f * B) := by
  unfold commuteTags
  ipra_enter [hj] with [hd,hi,hk] using [subst_entry,subst_move]
  ipra_scope j sh Δ shifting [i,k]
  ipra_rw [move_at i' (move_lt k' hd hj),move_at k' (move_lt i' hd hj),
    move_at k' hj,move_at i' hj] using [subst_rotate]
  exact rotate_commute j hd hi (lt_of_lt_of_le hk (le_of_lt hi))
    (.impI (lt_irrefl _ _ (lt_congr (.eqRefl _) Prf.hyp0 hk.wk)))

#print axioms move_destination
#print axioms move_distinct
#print axioms move_labels
#print axioms moves_commute

end LeanProofs.IPRA.Analysis.RationalBlockProjection
