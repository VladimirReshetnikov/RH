import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBlockPrograms

/-! Decode a digit of the full support word. Its remainder gives
the place and its quotient indexes the local block. The
existence of a valid digit already implies that s is positive. -/

set_option autoImplicit false
set_option maxHeartbeats 245000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadKrylov (cut cut_before cut_after subst_cut)
open SpreadDualVolume (upper dimension subst_upper subst_dimension)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem block_address (r k s t : PTm n) (ht : Γ ⊢[PRAAx] lt t (upper r k*s)) :
    Γ ⊢[PRAAx] address blockDigits (dimension r k) s (blockParams r k s) t
      (inst2 blockReader t (blockParams r k s)) := by
  have pos := le_trans (Common.one_le_succ _) ht
  have hs : Γ ⊢[PRAAx] le one s := by ipra_pos with [pos]
  have h := Common.pos_of_one_le hs
  have small := Division.quo_lt_of_lt_mul h (lt_congr (.eqRefl _) (mul_comm _ _) ht)
  have digit := div_mod_at (x := t) h
  have v := valid_entry r k _ small
  unfold validEntry at v
  ipra_rcases v as ⟨e,hj,key⟩
  dsimp only [address]
  ipra_rw [block_reader,fst_pair,snd_pair]
  refine .andI digit.andE₂ (.andI e (.andI hj ?_))
  exact (block_digit _ _ _ _ _ _).eqTrans
    ((congrAdd ((congrMul key (.eqRefl _)).eqTrans (mul_comm _ _)) (.eqRefl _)).eqTrans digit.andE₁.eqSymm)

theorem block_addresses (r k s : PTm n) :
    Γ ⊢[PRAAx] addresses blockDigits blockReader (dimension r k) s (upper r k*s) (blockParams r k s) := by
  unfold addresses
  ipra_enter [ht] using [subst_blockParams,subst_dimension,subst_upper,subst_address]
  exact block_address _ _ _ _ ht

#print axioms block_address
#print axioms block_addresses

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
