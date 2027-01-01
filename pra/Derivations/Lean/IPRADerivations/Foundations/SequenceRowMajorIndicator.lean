import IPRADerivations.Foundations.IntervalBranch
import IPRADerivations.Foundations.SequenceRowMajorAddresses

/-! # Appending row-major indicator tables to a prefix

Keep the first r entries of V. At each later position j, only row A[j]
of the new table uses the consecutive addresses starting at b+1+j*N.
Every other row uses the same address b. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Foundations.SequenceRowMajor

open_ipra
open IntervalBranch (below subst_below of_lt of_le)
open MasterCertificate (entry subst_entry sequence subst_sequence sequence_length)
open SequenceComposition (length)
open Table (table table_lookup subst_table)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def indicatorCell : PTm 3 :=
  let p := fstT (var 2)
  sndT p + eqb (var 0) (fstT p) * succ (sndT (var 2) + var 1)

private def indicatorBody : PTm 2 :=
  let j := var 0
  let src := fstT (var 1)
  let dims := fstT (sndT (var 1))
  let tail := sndT (sndT (var 1))
  let N := fstT tail
  let data := pairT (pairT (entry (sndT src) j) (sndT tail)) (j*N)
  below j (fstT dims) (entry (fstT src) j) (table indicatorCell (sndT dims) N data)

def indicatorRows (V A r k c N b : PTm n) :=
  sequence indicatorBody k (pairT (pairT V A) (pairT (pairT r c) (pairT N b)))

ipra_subst indicatorRows [subst_sequence,subst_pairT]

theorem indicatorRows_length (V A r k c N b : PTm n) :
    Γ ⊢[PRAAx] length (indicatorRows V A r k c N b) ≐ k :=
  sequence_length _ _ _

private theorem indicatorRows_read (V A r k c N b j : PTm n) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] entry (indicatorRows V A r k c N b) j ≐
      below j r (entry V j) (table indicatorCell c N (pairT (pairT (entry A j) b) (j*N))) := by
  ipra_seq hj [indicatorBody,subst_below,subst_entry,subst_table,subst_pairT,PTm.subst_mul]

theorem indicatorRows_prefix (V A r k c N b j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j k) (hr : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] entry (indicatorRows V A r k c N b) j ≐ entry V j :=
  (indicatorRows_read V A r k c N b j hj).eqTrans (of_lt _ _ hr)

theorem indicatorRows_at (V A r k c N b j i l : PTm n)
    (hj : Γ ⊢[PRAAx] lt j k) (hr : Γ ⊢[PRAAx] le r j)
    (hi : Γ ⊢[PRAAx] lt i c) (hl : Γ ⊢[PRAAx] lt l N) :
    Γ ⊢[PRAAx] entry (entry (entry (indicatorRows V A r k c N b) j) i) l ≐
      b + eqb i (entry A j) * succ (j*N+l) := by
  have e := (indicatorRows_read V A r k c N b j hj).eqTrans (of_le _ _ hr)
  ipra_rw [e] using [subst_entry]
  refine (table_lookup _ _ _ _ _ _ hi hl).eqTrans ?_
  ipra_eval! [indicatorCell,subst_eqb,PTm.subst_mul,PTm.subst_add,PTm.subst_succ]

theorem indicatorRows_hit (V A r k c N b j i l : PTm n)
    (hj : Γ ⊢[PRAAx] lt j k) (hr : Γ ⊢[PRAAx] le r j)
    (hi : Γ ⊢[PRAAx] lt i c) (hl : Γ ⊢[PRAAx] lt l N) (hit : Γ ⊢[PRAAx] i ≐ entry A j) :
    Γ ⊢[PRAAx] entry (entry (entry (indicatorRows V A r k c N b) j) i) l ≐
      b + succ (j*N+l) :=
  (indicatorRows_at V A r k c N b j i l hj hr hi hl).eqTrans
    (congrAdd (.eqRefl b) ((congrMul (eqb_of_eq hit) (.eqRefl _)).eqTrans (one_mul _)))

theorem indicatorRows_miss (V A r k c N b j i l : PTm n)
    (hj : Γ ⊢[PRAAx] lt j k) (hr : Γ ⊢[PRAAx] le r j)
    (hi : Γ ⊢[PRAAx] lt i c) (hl : Γ ⊢[PRAAx] lt l N) (miss : Γ ⊢[PRAAx] neg (i ≐ entry A j)) :
    Γ ⊢[PRAAx] entry (entry (entry (indicatorRows V A r k c N b) j) i) l ≐ b + zero :=
  (indicatorRows_at V A r k c N b j i l hj hr hi hl).eqTrans
    (congrAdd (.eqRefl b) ((congrMul (eqb_of_ne miss) (.eqRefl _)).eqTrans (zero_mul _)))

#print axioms subst_indicatorRows
#print axioms indicatorRows_length
#print axioms indicatorRows_read
#print axioms indicatorRows_prefix
#print axioms indicatorRows_at
#print axioms indicatorRows_hit
#print axioms indicatorRows_miss

end LeanProofs.IPRA.Foundations.SequenceRowMajor
