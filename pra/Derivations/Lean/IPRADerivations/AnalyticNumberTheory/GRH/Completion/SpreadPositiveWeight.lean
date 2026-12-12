import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTranslatedMoment
import IPRADerivations.Core.BlockSum

/-! Group the reference second moment by translate. The coefficient
at s is the sum of the d² squared cross-Gram entries between the
identity translate and s. The same integer is also available in
column-major order for evaluating the rational trace. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPositiveWeight

open_ipra
open SpreadGramEntries (Coordinates)
open SpreadTranslatedTable (reference)
open LeanProofs.IPRA.BlockSum (blkB blk_at block_sum flatB flat_at flatten)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def window (X : Coordinates) (G d y s i : PTm n) :=
  ap2 (sumF (offB (reference X))) d (pairT (i*(G*d)+s*d) y)

ipra_subst window

def blocks (X : Coordinates) : PTm 3 :=
  window X (succ (fstT (var 2))) (fstT (sndT (var 2))) (var 2) (var 0) (var 1)

def coefficient (X : Coordinates) : PTm 2 :=
  inst2 (oB (blocks X)) (var 0) (pairT (fstT (sndT (var 1))) (var 1))

def entries (X : Coordinates) : PTm 3 :=
  let y := sndT (var 2)
  let G := succ (fstT y)
  let d := fstT (sndT y)
  let s := fstT (var 2)
  inst2 (reference X) (var 1*(G*d)+(s*d+var 0)) y

def body (X : Coordinates) : PTm 2 := flatB (entries X)

variable (X : Coordinates) (G d y : PTm n)
  (hG : Γ ⊢[PRAAx] succ (fstT y) ≐ G)
  (hd : Γ ⊢[PRAAx] fstT (sndT y) ≐ d)

include hd in
theorem coefficient_at (s : PTm n) :
    Γ ⊢[PRAAx] inst2 (coefficient X) s y ≐ inst2 (oB (blocks X)) s (pairT d y) := by
  change Γ ⊢[PRAAx] Syn.subst ![s,y] (coefficient X) ≐ _
  simp only [coefficient,subst_inst2,subst_pairT,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [hd]

include hG hd

theorem blocks_at (s i : PTm n) :
    Γ ⊢[PRAAx] inst3 (blocks X) s i y ≐ window X G d y s i := by
  change Γ ⊢[PRAAx] Syn.subst ![s,i,y] (blocks X) ≐ _
  simp only [blocks,subst_window,PTm.subst_succ,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  ipra_rw [hG,hd] using [subst_window]

theorem entries_at (s i j : PTm n) :
    Γ ⊢[PRAAx] inst3 (entries X) j i (pairT s y) ≐
      inst2 (reference X) (i*(G*d)+(s*d+j)) y := by
  change Γ ⊢[PRAAx] Syn.subst ![j,i,pairT s y] (entries X) ≐ _
  simp only [entries,subst_inst2,PTm.subst_add,PTm.subst_mul,PTm.subst_succ,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]
  ipra_rw [fst_pair _ _,snd_pair _ _,hG,hd]

theorem total :
    Γ ⊢[PRAAx] ap2 (sumF (coefficient X)) G y ≐ ap2 (sumF (reference X)) (d*(G*d)) y := by
  refine Prf.eqTrans ?_ ((fubini (blocks X) G d y).eqTrans
    (Prf.eqTrans ?_ (block_sum (reference X) d (G*d) y).eqSymm))
  · apply sum_congr_bounded
    ipra_enter [_hs] with [hd]
    exact coefficient_at X _ _ hd _
  apply sum_congr_bounded
  ipra_enter [_hi] with [hG,hd]
  refine (pB_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (blk_at _ _ _ _).eqSymm)
  refine Prf.eqTrans ?_ (block_sum (offB (reference X)) _ _ _).eqSymm
  apply sum_congr_bounded
  ipra_enter [_hs] with [hG,hd]
  rw [inst2_colB]
  ipra_rw [fst_pair _ _,snd_pair _ _,blocks_at X _ _ _ hG hd _ _,blk_at _ _ _ _] using [subst_window]
  unfold window
  apply sum_congr_bounded
  ipra_enter [_hj]
  ipra_rw [inst2_offB_pair _ _ _ _,inst2_offB_pair _ _ _ _,inst2_offB_pair _ _ _ _]
  exact congrInst2 _ (by ipra_ring) (.eqRefl _)

theorem regroup (s : PTm n) (h : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] ap2 (sumF (body X)) (d*d) (pairT d (pairT s y)) ≐ inst2 (coefficient X) s y := by
  refine (flatten (entries X) (Common.pos_of_one_le h)).eqTrans
    ((fubini (entries X) d d (pairT s y)).eqTrans (Prf.eqTrans ?_
      ((coefficient_at X _ _ hd s).eqTrans (oB_at _ _ _ _)).eqSymm))
  apply sum_congr_bounded
  ipra_enter [_hi] with [hG,hd]
  rw [inst2_rowB]
  ipra_rw [pB_at _ _ _ _,fst_pair _ _,snd_pair _ _,blocks_at X _ _ _ hG hd _ _] using [subst_window]
  unfold window
  apply sum_congr_bounded
  ipra_enter [_hj] with [hG,hd]
  rw [inst2_colB]
  ipra_rw [fst_pair _ _,snd_pair _ _,entries_at X _ _ _ hG hd _ _ _,inst2_offB_pair _ _ _ _]
  exact congrInst2 _ (by ipra_ring) (.eqRefl _)

#print axioms total
#print axioms regroup

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPositiveWeight
