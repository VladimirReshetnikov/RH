import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBlockRestriction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitChainForm

/-! Across a cut of the chain there is just one possible edge.
The acceptance equations therefore force all entries crossing
that cut, including the zeros in the extra central coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadKrylov (cut cut_before cut_after subst_cut)
open SpreadDualVolume (upper dimension subst_upper subst_dimension)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def chainMatrix (p r k s d g : PTm n) :=
  changedBlock p r k s (chainForm p r k s) d g

def chainBit (p r k s d g : PTm n) :=
  blockBit p r k s (chainForm p r k s) d g

def chainScalar (p d : PTm n) := succ (rem d (pred p))

ipra_subst chainMatrix
ipra_subst chainBit
ipra_subst chainScalar [rem,subst_ap2]

theorem level_le (r i : PTm n) : Γ ⊢[PRAAx] le (chainLevel r i) i := by
  unfold chainLevel
  ipra_cases (lt_or_le i (succ (r+r))) as [early,extra]
  · exact le_congr (cut_before _ _ early).eqSymm (.eqRefl _) (le_refl _)
  · ipra_rw [cut_after _ _ extra]
    ipra_le! with [extra]

theorem edge_crossing (r t i j x : PTm n)
    (ht : Γ ⊢[PRAAx] lt t (r+r)) (high : Γ ⊢[PRAAx] lt t (chainLevel r i))
    (low : Γ ⊢[PRAAx] le (chainLevel r j) t) :
    Γ ⊢[PRAAx] edge r i j*x ≐ eqb t j*(eqb (succ t) i*x) := by
  unfold edge
  ipra_cases (lt_or_le j (r+r)) as [line,extra] with [ht,high,low]
  · have e := cut_before j r (Order.succ_le_succ (le_of_lt line))
    have hj := le_congr e (.eqRefl _) low
    ipra_rw [cut_before _ _ line]
    ipra_cases (lt_or_eq_of_le hj) as [before,atCut] with [high]
    · have gap := lt_of_le_of_lt before (lt_of_lt_of_le high (level_le r i))
      ipra_rw [eqb_zero_of_lt gap,eqb_of_ne (Order.ne_symm (Common.ne_of_lt before)),zero_mul,zero_mul]
    · ipra_rw [eqb_of_eq atCut.eqSymm,atCut,one_mul]
  · ipra_rw [cut_after _ _ extra,eqb_zero_of_lt (lt_of_lt_of_le ht extra),zero_mul,zero_mul]

theorem chain_crossing (p r k s d g l t i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hl : Γ ⊢[PRAAx] lt l s)
    (ht : Γ ⊢[PRAAx] lt t (r+r)) (hi : Γ ⊢[PRAAx] lt i (dimension r k))
    (hj : Γ ⊢[PRAAx] lt j (dimension r k)) (high : Γ ⊢[PRAAx] lt t (chainLevel r i))
    (low : Γ ⊢[PRAAx] le (chainLevel r j) t) (pass : Γ ⊢[PRAAx] chainBit p r k s d g ≐ one) :
    Γ ⊢[PRAAx] cell p (dimension r k) (chainMatrix p r k s d g) l (toBlock r k i) (toBlock r k j) ≐
      rem (eqb t j*(eqb (succ t) i*chainScalar p d)) p := by
  have a := lower_positions r k i j hi hj (lt_of_le_of_lt low high)
  refine (lower_block p r k s _ d g l _ _ hp hl (to_block _ _ _ hi).andE₁ a.andE₁ a.andE₂ pass).eqTrans ?_
  exact congrAp2 remF ((congrMul (chain_entry _ _ _ _ _ _ _ hp hl hi hj) (.eqRefl _)).eqTrans
    (edge_crossing _ _ _ _ _ ht high low)) (.eqRefl _)

#print axioms edge_crossing
#print axioms chain_crossing

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
