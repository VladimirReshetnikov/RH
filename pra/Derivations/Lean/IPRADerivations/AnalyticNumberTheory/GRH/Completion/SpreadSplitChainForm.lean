import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitChainLevels

/-! Use the normalized functional with coefficient one along
each consecutive pair of chain coordinates. In the original
block order the distinguished central position is r and
all the other central coordinates are skipped. -/

set_option autoImplicit false
set_option maxHeartbeats 275000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadKrylov (cut cut_before cut_after subst_cut)
open SpreadDualVolume (upper dimension subst_upper subst_dimension)
open SpreadKrylov (word read_word subst_word args subst_args)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def edge (r i j : PTm n) := cut j (r+r) (eqb (succ j) i) zero

def edgeBody : PTm 2 :=
  let r := fstT (sndT (var 1))
  let k := sndT (sndT (var 1))
  edge r (fromBlock r k (var 0)) (fromBlock r k (fstT (var 1)))

def chainColumn : PTm 2 :=
  word edgeBody (fstT (fstT (var 1))) (sndT (fstT (var 1))) (pairT (var 0) (fstT (sndT (var 1))))

def chainForm (p r k s : PTm n) := build chainColumn p (dimension r k) s (pairT r k)

ipra_subst edge
ipra_subst chainForm

theorem edge_at (r k i j : PTm n) :
    Γ ⊢[PRAAx] inst2 edgeBody i (pairT j (pairT r k)) ≐ edge r (fromBlock r k i) (fromBlock r k j) := by
  ipra_eval [edgeBody,subst_edge,subst_fromBlock]

theorem chain_column (p N r k l j : PTm n) :
    Γ ⊢[PRAAx] inst2 chainColumn j (args p N (pairT r k) l) ≐ word edgeBody p N (pairT j (pairT r k)) := by
  unfold args
  ipra_eval [chainColumn,subst_word]

theorem edge_lt (p r i j : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] lt (edge r i j) p := by
  unfold edge
  ipra_cases (lt_or_le j (r+r)) as [low,high] with [hp]
  · exact lt_congr (cut_before _ _ low).eqSymm (.eqRefl _) (lt_of_le_of_lt (Common.eqb_le_one _ _) hp)
  · exact lt_congr (cut_after _ _ high).eqSymm (.eqRefl _) (le_trans Common.one_le_two hp)

theorem chain_entry (p r k s l i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hl : Γ ⊢[PRAAx] lt l s)
    (hi : Γ ⊢[PRAAx] lt i (dimension r k)) (hj : Γ ⊢[PRAAx] lt j (dimension r k)) :
    Γ ⊢[PRAAx] cell p (dimension r k) (chainForm p r k s) l (toBlock r k i) (toBlock r k j) ≐
      edge r i j := by
  have a := to_block _ _ _ hi
  have b := to_block _ _ _ hj
  refine (build_cell _ _ _ _ _ _ _ _ hp hl a.andE₁ b.andE₁).eqTrans ?_
  ipra_rw [chain_column] using [subst_digit]
  refine (read_word _ _ _ _ _ hp a.andE₁).eqTrans ?_
  ipra_rw [edge_at,a.andE₂,b.andE₂] using [subst_edge]
  exact Euler.rem_small hp (edge_lt _ _ _ _ hp)

#print axioms chain_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
