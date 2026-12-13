import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityInterleave

/-! Bounds and decoding for the row-major indices with two direction bits or a single parity bit. -/

set_option autoImplicit false
set_option maxHeartbeats 120000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityOrdinal

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalVacuumJacobiSigmaParityInterleave (tag subst_tag bit_bound interleave inst_congr)
open TerminalVacuumJacobiSigmaParityInverse (bit)
open TerminalVacuumJacobiSigmaParityRank (count subst_count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rectangle (D i j : PTm n) := D*i+j
def source (H j k l r : PTm n) := tag (tag (rectangle H j k) l) r
def target (L t u b : PTm n) := tag (rectangle (count L) t u) b
def lengthIn (H : PTm n) := two*(two*(H*H))
def lengthOut (L : PTm n) := two*(count L*count L)
ipra_subst rectangle
ipra_subst source
ipra_subst target
ipra_subst lengthIn
ipra_subst lengthOut

theorem span (D M i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] lt (D*i+j) (D*M) := by
  have h := mul_le_mul_left D hi
  have s : Γ ⊢[PRAAx] succ (D*i+j) ≐ D*i+succ j := by ipra_ring
  exact le_trans (le_congr s.eqSymm (mul_succ _ _).eqSymm (add_le_add_left (D*i) hj)) h

theorem source_bound (left right : Bool) (H j k : PTm n)
    (hj : Γ ⊢[PRAAx] lt j H) (hk : Γ ⊢[PRAAx] lt k H) :
    Γ ⊢[PRAAx] lt (source H j k (bit left) (bit right)) (lengthIn H) :=
  span _ _ _ _ (span _ _ _ _ (span _ _ _ _ hj hk) (bit_bound left)) (bit_bound right)

theorem target_bound (odd : Bool) (L t u : PTm n)
    (ht : Γ ⊢[PRAAx] lt t (count L)) (hu : Γ ⊢[PRAAx] lt u (count L)) :
    Γ ⊢[PRAAx] lt (target L t u (bit odd)) (lengthOut L) :=
  span _ _ _ _ (span _ _ _ _ ht hu) (bit_bound odd)

theorem decompose (D M i : PTm n) (hd : Γ ⊢[PRAAx] le one D) (hi : Γ ⊢[PRAAx] lt i (D*M)) :
    Γ ⊢[PRAAx] lt (quo i D) M ⋏ lt (rem i D) D ⋏ (i ≐ rectangle D (quo i D) (rem i D)) := by
  have a := div_mod_at (x := i) (Common.pos_of_one_le hd)
  refine .andI ?_ (.andI a.andE₂ a.andE₁)
  refine .orE (lt_or_le (quo i D) M) Prf.hyp0 ?_
  have less := le_trans (mul_le_mul_left D (show le M (quo i D) :: Γ ⊢[PRAAx] le M (quo i D) from Prf.hyp0))
    (le_add_right _ (rem i D))
  exact lt_irrefl i _ (le_trans hi.wk (le_congr (.eqRefl _) a.andE₁.wk.eqSymm less))

theorem split_bit (M i : PTm n) (hi : Γ ⊢[PRAAx] lt i (two*M)) :
    Γ ⊢[PRAAx] lt (quo i two) M ⋏
      ((i ≐ tag (quo i two) zero) ⋎ (i ≐ tag (quo i two) one)) := by
  have a := decompose two M i Common.one_le_two hi
  refine .andI a.andE₁ (.orE (lt_or_le zero (rem i two)) ?_ ?_)
  · ipra_branch pos with [a]
    have e := a.andE₂.andE₁
    have eq := le_antisymm (show lt zero (rem i two) :: Γ ⊢[PRAAx] le (rem i two) one by ipra_le sl e) pos
    exact .orI₂ (a.andE₂.andE₂.eqTrans (congrAdd (.eqRefl _) eq))
  · exact .orI₁ (a.andE₂.andE₂.wk.eqTrans (congrAdd (.eqRefl _) (le_antisymm Prf.hyp0 (zero_le _))))

#print axioms span
#print axioms source_bound
#print axioms target_bound
#print axioms decompose
#print axioms split_bit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityOrdinal
