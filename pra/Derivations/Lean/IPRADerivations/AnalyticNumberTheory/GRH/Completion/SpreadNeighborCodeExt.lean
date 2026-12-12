import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTagExt
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBasisChange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborAtlas
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborRecord

/-! Reverse codes with decoded record addresses.

An atlas slot is read using owner, mark and orientation. Its raw
number need not itself be a pair code. Pass the reconstructed
record to the local vector and row programs. Then packing the
reverse code at the reconstructed record gives exactly the same
answer as computing it directly at the slot. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCodeExt

open_ipra
open SpreadNeighborVectorExt (agrees digits read position_eq tag_eq)
open SpreadNeighborAtlas (owner mark orientation record owner_at mark_at orientation_at
  subst_owner subst_mark subst_orientation subst_record)
open SpreadNeighborGenerator (position)
open SpreadNeighborBasisChange (Basis negative negative_at)
open SpreadNeighborMatrix (transpose transpose_at pivotRow)
open SpreadNeighborRecord (data address lookup lookup_at subst_data)
open SpreadNeighborPlaces (digits_at subst_payload)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def repack (d : PTm n) := record (owner d) (mark d) (orientation d)

def decoded (v : PTm 2) : PTm 2 :=
  let u := sndT (var 1)
  inst2 v (var 0) (pairT (fstT (var 1)) (pairT (repack (fstT u)) (sndT u)))

def localBasis (H : Basis) : Basis :=
  {H with mark := decoded H.mark, row := decoded H.row}

def localCode (H : Basis) (p i f d y : PTm n) :=
  SpreadNeighborRecord.record (negative H) H.mark p i f (pairT d y)

ipra_subst repack [subst_record,subst_owner,subst_mark,subst_orientation]
ipra_subst localCode [SpreadNeighborRecord.subst_record]

theorem idempotent (d : PTm n) : Γ ⊢[PRAAx] repack (repack d) ≐ repack d := by
  unfold repack
  ipra_rw [owner_at,mark_at,orientation_at] using [subst_record]

theorem decoded_at (v : PTm 2) (k l d y : PTm n) :
    Γ ⊢[PRAAx] inst2 (decoded v) k (pairT l (pairT d y)) ≐
      inst2 v k (pairT l (pairT (repack d) y)) := by
  change Γ ⊢[PRAAx] Syn.subst ![k,pairT l (pairT d y)] (decoded v) ≐ _
  simp only [decoded,subst_pairT,subst_inst2,subst_repack,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [fst_pair,snd_pair] using [subst_repack]

theorem decoded_eq (v : PTm 2) (l d y : PTm n) :
    Γ ⊢[PRAAx] agrees (decoded v) (pairT l (pairT (repack d) y)) (pairT l (pairT d y)) := by
  ipra_enter using [subst_repack]
  ipra_rw [decoded_at,decoded_at,idempotent]

theorem local_read (H : Basis) (p i l x k : PTm n) :
    Γ ⊢[PRAAx] inst2 (lookup (transpose (negative H)) H.mark) k (pairT l (data p i x)) ≐
      inst2 H.row k (pairT l x) * inst2 H.mark (position H.mark p i (pairT l x)) (pairT l x) :=
  (lookup_at (transpose (negative H)) H.mark p i l x k).eqTrans
    ((transpose_at (negative H) k (position H.mark p i (pairT l x)) (pairT l x)).eqTrans
      (negative_at H (pairT l x) (position H.mark p i (pairT l x)) k))

theorem local_eq (H : Basis) (p i l x y : PTm n)
    (a : Γ ⊢[PRAAx] agrees H.mark (pairT l x) (pairT l y))
    (b : Γ ⊢[PRAAx] agrees H.row (pairT l x) (pairT l y)) :
    Γ ⊢[PRAAx] agrees (lookup (transpose (negative H)) H.mark)
      (pairT l (data p i x)) (pairT l (data p i y)) := by
  ipra_enter with [a,b] using [SpreadNeighborVectorExt.subst_agrees,subst_data]
  refine (local_read H (Syn.shift p) (Syn.shift i) (Syn.shift l) (Syn.shift x) (var 0)).eqTrans
    (.eqTrans ?_ (local_read H (Syn.shift p) (Syn.shift i) (Syn.shift l) (Syn.shift y) (var 0)).eqSymm)
  have h := position_eq (Syn.shift p) (Syn.shift i) a
  exact congrMul (read (var 0) b) ((read _ a).eqTrans (congrInst2 H.mark h (.eqRefl _)))

theorem packed_eq (H : Basis) (p i f d y : PTm n) :
    Γ ⊢[PRAAx] localCode (localBasis H) p i f (repack d) y ≐
      localCode (localBasis H) p i f d y := by
  apply digits
  ipra_enter using [subst_payload,subst_data,subst_repack]
  ipra_rw [digits_at,digits_at]
  apply tag_eq
  exact local_eq (localBasis H) _ _ _ _ _
    (decoded_eq H.mark _ _ _) (decoded_eq H.row _ _ _)

#print axioms packed_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCodeExt
