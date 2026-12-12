import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitAcceptedCell

/-! An accepted basis puts the dual tuple in the prescribed
lower blocks. Its entries there agree with a scalar multiple of
the original functional at the same place. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadKrylov (cut cut_before cut_after subst_cut)
open SpreadDualVolume (upper dimension subst_upper subst_dimension)
open SpreadDualVolume (support subst_support)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def blockBit (p r k s B d g : PTm n) :=
  accepted (matrixCode blockDigits) (formCode blockDigits) blockDual (support p r k s)
    d g (data p (dimension r k) s (blockPayload p r k s B))

def changedBlock (p r k s B d g : PTm n) :=
  changedDual blockDual p (dimension r k) s (blockPayload p r k s B) d g

ipra_subst blockBit
ipra_subst changedBlock

theorem below_index (r k i j : PTm n) (hi : Γ ⊢[PRAAx] lt i (dimension r k))
    (e : Γ ⊢[PRAAx] lt j i) (side : Γ ⊢[PRAAx] lt j r ⋎ le (rightStart r k) i) :
    Γ ⊢[PRAAx] lt (blockIndex r k j i) (upper r k) := by
  ipra_cases (lt_or_le j r) as [early,later] with [e,hi,side]
  · exact (first_entry _ _ _ _ e early hi).andE₁
  · refine (last_entry _ _ _ _ e later ?_ hi).andE₁
    ipra_cases side as [early,last] with [later]
    · exact lt_irrefl _ _ (le_trans early later)
    · exact last

theorem lower_block (p r k s B d g l i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hl : Γ ⊢[PRAAx] lt l s)
    (hi : Γ ⊢[PRAAx] lt i (dimension r k)) (e : Γ ⊢[PRAAx] lt j i)
    (side : Γ ⊢[PRAAx] lt j r ⋎ le (rightStart r k) i)
    (pass : Γ ⊢[PRAAx] blockBit p r k s B d g ≐ one) :
    let N := dimension r k
    Γ ⊢[PRAAx] cell p N (changedBlock p r k s B d g) l i j ≐
      rem (cell p N B l i j * succ (rem d (pred p))) p := by
  intro N
  have low := lt_congr (block_digit r k s l j i).eqSymm (.eqRefl _)
    (Order.mul_add_lt_mul (below_index _ _ _ _ hi e side) hl)
  refine accepted_cell blockDigits blockReader blockDual p N s (upper r k*s) (blockParams r k s)
    B d g l i j hp hl hi (lt_of_le_of_lt (le_of_lt e) hi) (block_returns _ _ _) low ?_
  ipra_rw [← pw_pow p (upper r k) s] using [subst_accepted]
  exact pass

#print axioms below_index
#print axioms lower_block

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
