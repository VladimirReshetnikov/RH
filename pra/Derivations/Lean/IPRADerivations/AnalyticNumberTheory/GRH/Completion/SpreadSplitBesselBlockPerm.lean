import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselBlocks

/-! The last-coordinate action is a permutation of the whole
table. Both inverse equations hold even on the last block. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianRationalPermutationSum (boundedRange inverseLaw contract range_at inverse_at
  subst_boundedRange subst_inverseLaw subst_contract)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem block_range (f : PTm 2) (C g G u : PTm n)
    (hp : Γ ⊢[PRAAx] le one G)
    (hf : Γ ⊢[PRAAx] boundedRange f G (pairT g (pairT G u))) :
    Γ ⊢[PRAAx] boundedRange (onBlocks f) (C*G) (pairT g (pairT G u)) := by
  unfold boundedRange
  ipra_enter [hi] with [hp,hf] using [subst_boundedRange]
  have pos := Common.pos_of_one_le hp
  have hq := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm _ _) hi)
  have r := range_at _ _ _ _ hf (div_mod_at (x := var 0) pos).andE₂
  exact lt_congr (on_blocks f _ _ _ _).eqSymm (.eqRefl _) (Order.mul_add_lt_mul hq r)

theorem block_inverse (f h : PTm 2) (C g G u : PTm n)
    (hp : Γ ⊢[PRAAx] le one G)
    (hf : Γ ⊢[PRAAx] boundedRange f G (pairT g (pairT G u)))
    (inv : Γ ⊢[PRAAx] inverseLaw f h G (pairT g (pairT G u))) :
    Γ ⊢[PRAAx] inverseLaw (onBlocks f) (onBlocks h) (C*G) (pairT g (pairT G u)) := by
  unfold inverseLaw
  ipra_enter [_hi] with [hp,hf,inv] using [subst_boundedRange,subst_inverseLaw]
  have a := div_mod_at (x := var 0) (Common.pos_of_one_le hp)
  have b := inverse_at _ _ _ _ _ inv a.andE₂
  exact (twice f h _ _ _ _ _ hp hf).eqTrans ((congrAdd (mul_comm _ _) b).eqTrans a.andE₁.eqSymm)

theorem block_perm (f h : PTm 2) (C g G u : PTm n)
    (hp : Γ ⊢[PRAAx] le one G)
    (a : Γ ⊢[PRAAx] contract f h G (pairT g (pairT G u))) :
    Γ ⊢[PRAAx] contract (onBlocks f) (onBlocks h) (C*G) (pairT g (pairT G u)) := by
  unfold contract at a
  ipra_rcases a as ⟨r,s,v,w⟩
  exact .andI (block_range _ _ _ _ _ hp r) (.andI (block_range _ _ _ _ _ hp s)
    (.andI (block_inverse _ _ _ _ _ _ hp r v) (block_inverse _ _ _ _ _ _ hp s w)))

#print axioms block_perm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
