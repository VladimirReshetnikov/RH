import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBlockIndex

/-! Every digit in the rectangular indexing gives a valid strict
upper block entry and the index of this entry is the original
digit. The initial segment in each strip belongs to its column. -/

set_option autoImplicit false
set_option maxHeartbeats 310000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadKrylov (cut cut_before cut_after subst_cut)
open SpreadDualVolume (upper dimension subst_upper subst_dimension)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def validEntry (r k t x : PTm n) :=
  lt (fstT x) (sndT x) ⋏ lt (sndT x) (dimension r k) ⋏
    blockIndex r k (fstT x) (sndT x) ≐ t

ipra_subst validEntry

theorem vertical (r k a b : PTm n) (ha : Γ ⊢[PRAAx] lt a r)
    (lo : Γ ⊢[PRAAx] lt b (succ (k+a))) :
    Γ ⊢[PRAAx] validEntry r k (a*width r k+b) (inBlock r k a b) := by
  unfold inBlock validEntry
  ipra_rw [cut_before _ _ lo] using [subst_blockIndex]
  ipra_rw [fst_pair,snd_pair] using [subst_blockIndex]
  have e : Γ ⊢[PRAAx] lt (r+b) (rightStart r k+a) := by ipra_le! with [lo] using [rightStart]
  refine .andI e (.andI ?_ ?_)
  · ipra_le! with [ha] using [rightStart,dimension]
  · refine (index_last _ _ _ _ e (le_add_right _ _) (le_add_right _ _)).eqTrans ?_
    exact congrAdd (congrMul (add_monus' _ _) (.eqRefl _)) (add_monus' _ _)

theorem horizontal (r k a b : PTm n) (ha : Γ ⊢[PRAAx] lt a r)
    (hb : Γ ⊢[PRAAx] lt b (width r k)) (high : Γ ⊢[PRAAx] le (succ (k+a)) b) :
    Γ ⊢[PRAAx] validEntry r k (a*width r k+b) (inBlock r k a b) := by
  unfold inBlock validEntry
  ipra_rw [cut_after _ _ high] using [subst_blockIndex]
  ipra_rw [fst_pair,snd_pair] using [subst_blockIndex]
  have fit : Γ ⊢[PRAAx] le k b := by ipra_le! with [high]
  have split := eq_add_of_le fit
  have e : Γ ⊢[PRAAx] lt a (monus b k) := by ipra_le! with [high,split]
  refine .andI e (.andI ?_ ?_)
  · ipra_le! with [hb,split] using [width]
  · exact (index_first _ _ _ _ e ha).eqTrans
      (congrAdd (.eqRefl _) ((add_comm _ _).eqTrans split.eqSymm))

theorem valid_entry (r k t : PTm n) (ht : Γ ⊢[PRAAx] lt t (upper r k)) :
    Γ ⊢[PRAAx] validEntry r k t (blockEntry r k t) := by
  let W := width r k
  have pos := Common.pos_of_one_le (block_width (Γ := Γ) r k)
  have e := div_mod_at (x := t) pos
  have ha := Division.quo_lt_of_lt_mul pos
    (lt_congr (.eqRefl _) ((block_size r k).eqTrans (mul_comm _ _)) ht)
  have recode := e.andE₁.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  have v : Γ ⊢[PRAAx] validEntry r k (quo t W * W + rem t W) (blockEntry r k t) := by
    ipra_cases (lt_or_le (rem t W) (succ (k+quo t W))) as [lo,high] with [ha,e]
    · exact vertical _ _ _ _ ha lo
    · exact horizontal _ _ _ _ ha e.andE₂ high
  ipra_rw [← recode] at v using [subst_validEntry]
  exact v

#print axioms vertical
#print axioms horizontal
#print axioms valid_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
