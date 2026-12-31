import IPRADerivations.Foundations.SignedRowMajor
import IPRADerivations.Foundations.SignedBlockSum
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.RewriteTactics

/-! # Weighted copies of a signed matrix along a block diagonal

Stacking a family of vectors in row-major order lets each scaled copy
act on its own vector. The scale may depend on the block number. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.ZB

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def stacked (f : ZB) := rowMajor f (pairT (var 0) (var 1))

theorem stacked_at (f : ZB) (N x j i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] ZT.eq ((stacked f).val (j*N+i) (pairT N x)) (f.val i (pairT j x)) := by
  have h := rowMajor_at f (pairT (var 0) (var 1)) N x j i hi
  rw [inst2,subst_pairT] at h
  exact h

def blockParams (N p z : PTm n) := pairT N (pairT p z)
ipra_subst blockParams [subst_pairT]

private def weightedEntry (R w : ZB) : ZT 5 :=
  let j := quo (var 1) (var 2)
  ZT.ofNat (eqb (quo (var 0) (var 2)) j) *
    (w.val j (var 4) * R.val (rem (var 0) (var 2)) (pairT (rem (var 1) (var 2)) (var 3)))

def weightedBlocks (R w : ZB) := bundle (weightedEntry R w)

theorem weighted_blocks_at (R w : ZB) (N p z j i k l : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hl : Γ ⊢[PRAAx] lt l N) :
    Γ ⊢[PRAAx] ZT.eq ((weightedBlocks R w).val (k*N+l) (pairT (j*N+i) (blockParams N p z)))
      (ZT.ofNat (eqb k j) * (w.val j z * R.val l (pairT i p))) := by
  have t := bundle_at (Γ := Γ) (weightedEntry R w) (k*N+l) ![j*N+i,N,p,z]
  simp only [weightedEntry,ZT.subst_mul,ZT.subst_ofNat,subst_eqb,subst_val,subst_pairT,
    quo,rem,subst_ap2] at t
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ i) hi)
  have r := div_mod_unique_at pos (congrAdd (mul_comm j N) (.eqRefl i)) hi
  have c := div_mod_unique_at pos (congrAdd (mul_comm k N) (.eqRefl l)) hl
  refine ZT.eq_trans t (ZT.derive ?_)
  simp only [ZT.toZ_mul]
  exact congrArg₂ (· * ·) (ZT.toZ_eq (ZT.ofNat_congr (Common.congrEqb c.andE₁ r.andE₁)))
    (congrArg₂ (· * ·) (toZ_val_congr w r.andE₁ (.eqRefl z))
      (toZ_val_congr R c.andE₂ (congrPairT r.andE₂ (.eqRefl p))))

theorem symmetric_at {R : ZB} {N p i l : PTm n}
    (hr : Γ ⊢[PRAAx] symmetric R N p) (hi : Γ ⊢[PRAAx] lt i N) (hl : Γ ⊢[PRAAx] lt l N) :
    Γ ⊢[PRAAx] ZT.eq (R.val l (pairT i p)) (R.val i (pairT l p)) := by
  unfold symmetric at hr
  ipra_elim hr at i with [hi] using [Syn.subst_up_shift,ZT.subst_eq,subst_val,subst_pairT]
    at l with [hl] using [ZT.subst_eq,subst_val,subst_pairT]

private theorem weighted_symmetric_at (R w : ZB) (N p z j i k l : PTm n)
    (hr : Γ ⊢[PRAAx] symmetric R N p) (hi : Γ ⊢[PRAAx] lt i N) (hl : Γ ⊢[PRAAx] lt l N) :
    Γ ⊢[PRAAx] ZT.eq ((weightedBlocks R w).val (k*N+l) (pairT (j*N+i) (blockParams N p z)))
      ((weightedBlocks R w).val (j*N+i) (pairT (k*N+l) (blockParams N p z))) := by
  refine ZT.eq_trans (weighted_blocks_at R w N p z j i k l hi hl)
    (ZT.eq_trans ?_ (ZT.eq_symm (weighted_blocks_at R w N p z k l j i hl hi)))
  have h := symmetric_at hr hi hl
  ipra_rcases eq_or_ne k j as hit | miss with [h]
  · apply ZT.derive
    simp only [ZT.toZ_mul,ZT.toZ_eq h,toZ_val_congr w hit (.eqRefl z),
      ZT.toZ_ofNat]
    rw [natEq (eqb_comm j k)]
  · apply ZT.derive
    rw [ZT.toZ_mul,ZT.toZ_mul (ZT.ofNat (eqb j k)),ZT.toZ_ofNat,ZT.toZ_ofNat,
      natEq (eqb_comm j k),natEq (eqb_of_ne miss)]
    simp

theorem weighted_symmetric (R w : ZB) (N L p z : PTm n) (hr : Γ ⊢[PRAAx] symmetric R N p) :
    Γ ⊢[PRAAx] symmetric (weightedBlocks R w) (L*N) (blockParams N p z) := by
  unfold symmetric
  ipra_enter [hrow,hcol] with [hr] using [subst_symmetric,subst_blockParams]
  ipra_scope [s,t] sh Δ shifting [N,L,p,z]
  have r := rowMajor_index L' N' s hrow
  have c := rowMajor_index L' N' t hcol
  ipra_rw [r.andE₂.andE₂,c.andE₂.andE₂] using [ZT.subst_eq,subst_val,subst_pairT,subst_blockParams]
  exact weighted_symmetric_at R w N' p' z' _ _ _ _ hr r.andE₂.andE₁ c.andE₂.andE₁

private theorem weighted_term (R f w : ZB) (N p z x j i k l : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hl : Γ ⊢[PRAAx] lt l N) :
    Γ ⊢[PRAAx] ZT.eq ((dotBody (weightedBlocks R w) (stacked f)).val (k*N+l)
      (pairT (pairT (j*N+i) (blockParams N p z)) (pairT N x)))
      (ZT.ofNat (eqb k j) * (dotBody R f).weighted.val l
        (args (w.val j z) (pairT (pairT i p) (pairT j x)))) := by
  refine ZT.eq_trans (dot_at _ _ _ _ _) ?_
  ipra_rcases eq_or_ne k j as hit | miss with [hi,hl]
  · apply ZT.derive
    simp only [ZT.toZ_mul,ZT.toZ_eq (weighted_blocks_at R w N p z j i k l hi hl),
      ZT.toZ_eq (stacked_at f N x k l hl),toZ_val_congr f (.eqRefl l) (congrPairT hit (.eqRefl x)),
      ZT.toZ_eq (weighted_at (dotBody R f) (w.val j z) l (pairT (pairT i p) (pairT j x))),
      ZT.toZ_eq (dot_at R f (pairT i p) (pairT j x) l),_root_.mul_assoc]
  · apply ZT.derive
    simp [ZT.toZ_mul,ZT.toZ_eq (weighted_blocks_at R w N p z j i k l hi hl),
      ZT.toZ_ofNat,natEq (eqb_of_ne miss)]

ipra_subst args [subst_pairT]

theorem weighted_action (R f w : ZB) (L N p z x j i : PTm n)
    (hj : Γ ⊢[PRAAx] lt j L) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] ZT.eq ((action (weightedBlocks R w) (stacked f)).val (j*N+i)
      (actionArgs (L*N) (blockParams N p z) (pairT N x)))
      (w.val j z * (action R f).val i (actionArgs N p (pairT j x))) := by
  refine ZT.eq_trans (action_at _ _ _ _ _ _) (ZT.derive ?_)
  rw [ZT.toZ_mul,ZT.toZ_eq (action_at R f N p (pairT j x) i)]
  unfold dot
  rw [← weighted_sum]
  apply ZT.toZ_eq
  refine sum_block _ _ _ _ _ _ _ hj ?_
  ipra_enter [_hk,hl] with [hi] using [subst_args,subst_blockParams,subst_pairT,subst_val]
  ipra_scope [k,l] sh Δ shifting [N,p,z,x,j,i]
  exact weighted_term R f w N' p' z' x' j' i' k l hi hl

#print axioms stacked_at
#print axioms subst_blockParams
#print axioms weighted_blocks_at
#print axioms symmetric_at
#print axioms weighted_symmetric
#print axioms subst_args
#print axioms weighted_action

end LeanProofs.IPRA.ZB
