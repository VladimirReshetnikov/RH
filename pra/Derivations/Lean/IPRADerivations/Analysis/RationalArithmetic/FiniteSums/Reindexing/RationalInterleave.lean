import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalBlockPermutation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalRetraction

/-! # Exchange the two coordinates of a rectangular enumeration

In the new order every input block becomes a column. A permutation of
the blocks becomes the same permutation inside each output block. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalPermutationSum

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)
open GaussianRationalPermutationSum (boundedRange subst_boundedRange range_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M N i j z : PTm n} {p : PTm 2}

def exchange (M N i : PTm n) := rem i N*M + quo i N

def interleave : PTm 2 := exchange (fstT (var 1)) (sndT (var 1)) (var 0)
def separate : PTm 2 := exchange (sndT (var 1)) (fstT (var 1)) (var 0)

ipra_subst exchange [rem,quo]

theorem interleave_at (M N i : PTm n) :
    Γ ⊢[PRAAx] inst2 interleave i (pairT M N) ≐ exchange M N i := by
  ipra_eval [interleave,subst_exchange]

theorem separate_at (M N i : PTm n) :
    Γ ⊢[PRAAx] inst2 separate i (pairT M N) ≐ exchange N M i := by
  ipra_eval [separate,subst_exchange]

theorem exchange_block (M i : PTm n) (hn : Γ ⊢[PRAAx] le one N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] exchange M N (i*N+j) ≐ j*M+i := by
  have qr := BlockSum.qr_block (i := i) (Common.pos_of_one_le hn) hj
  exact congrAdd (congrMul qr.andE₂ (.eqRefl _)) qr.andE₁

theorem exchange_pair (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le one N)
    (hi : Γ ⊢[PRAAx] lt i (M*N)) :
    Γ ⊢[PRAAx] lt (exchange M N i) (N*M) ⋏ exchange N M (exchange M N i) ≐ i := by
  have pos := Common.pos_of_one_le hn
  have h := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm _ _) hi)
  have qr := div_mod_at (x := i) pos
  exact .andI (Order.mul_add_lt_mul qr.andE₂ h) ((exchange_block N (rem i N) hm h).eqTrans
    ((congrAdd (mul_comm _ _) (.eqRefl _)).eqTrans qr.andE₁.eqSymm))

theorem interleave_permutes (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] permutes interleave separate (M*N) (pairT M N) := by
  apply of_embeddings (M := N*M)
  · unfold embeds
    ipra_enter [hi] with [hm,hn] using [subst_inst2]
    ipra_rw [interleave_at,separate_at] using [subst_inst2]
    exact exchange_pair hm hn hi
  · unfold embeds
    ipra_enter [hi] with [hm,hn] using [subst_inst2]
    ipra_rw [separate_at,interleave_at] using [subst_inst2]
    exact exchange_pair hn hm hi

def permuteBlocks (p : PTm 2) : PTm 2 :=
  let N := fstT (var 1)
  inst2 p (quo (var 0) N) (sndT (var 1))*N + rem (var 0) N

theorem permuteBlocks_at (p : PTm 2) (N i z : PTm n) :
    Γ ⊢[PRAAx] inst2 (permuteBlocks p) i (pairT N z) ≐ inst2 p (quo i N) z*N + rem i N := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT N z] (permuteBlocks p) ≐ _
  simp only [permuteBlocks,PTm.subst_add,PTm.subst_mul,subst_ap2,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_inst2,subst_ap2]

theorem blocks_range (hn : Γ ⊢[PRAAx] le one N) (h : Γ ⊢[PRAAx] boundedRange p M z) :
    Γ ⊢[PRAAx] boundedRange (permuteBlocks p) (M*N) (pairT N z) := by
  unfold boundedRange
  ipra_enter [hi] with [hn,h] using [subst_boundedRange,subst_inst2]
  have pos := Common.pos_of_one_le hn
  have i := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm _ _) hi)
  exact lt_congr (permuteBlocks_at _ _ _ _).eqSymm (.eqRefl _)
    (Order.mul_add_lt_mul (range_at _ _ _ _ h i) (div_mod_at pos).andE₂)

theorem interleave_blocks (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le one N)
    (hi : Γ ⊢[PRAAx] lt i (M*N)) (p : PTm 2) (z : PTm n) :
    Γ ⊢[PRAAx] inst2 interleave (inst2 (permuteBlocks p) i (pairT N z)) (pairT M N) ≐
      inst2 (copies p) (inst2 interleave i (pairT M N)) (pairT M z) := by
  have pos := Common.pos_of_one_le hn
  have q := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm _ _) hi)
  ipra_rw [permuteBlocks_at,interleave_at,interleave_at] using [subst_inst2]
  exact (exchange_block _ _ hn (div_mod_at pos).andE₂).eqTrans (copies_block _ _ _ hm q).eqSymm

#print axioms interleave_permutes
#print axioms blocks_range
#print axioms interleave_blocks

end LeanProofs.IPRA.Analysis.RationalPermutationSum
