import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitDiagonalOutside

/-! The trace pairs the entry (i,j) of the chain with
the transposed entry of the variable matrix. On each
chain edge the diagonal weights differ by one power. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension upper support subst_dimension subst_upper subst_support)
open SpreadKrylov (args subst_args word read_word subst_word)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.EigenvalueBound (mB_at sum_scale)
open SpreadKrylov (cut_before cut_after)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Dilation

theorem edge_weight (r k a i j : PTm n) (low : Γ ⊢[PRAAx] lt (fromBlock r k j) (r+r))
    (hit : Γ ⊢[PRAAx] succ (fromBlock r k j) ≐ fromBlock r k i) :
    Γ ⊢[PRAAx] weight r k a j ≐ weight r k a i * a := by
  have t : Γ ⊢[PRAAx] lt (succ (fromBlock r k j)) (succ (r+r)) := by ipra_le! with [low]
  unfold weight chainLevel
  ipra_rw [← hit,cut_before _ _ t,cut_before _ _ (le_of_lt t),Common.monus_succ_of_lt low,pw_succ]
    using [SpreadKrylov.subst_cut]

theorem factor_scale (p r k a i j u v : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] isUnit p a)
    (e : Γ ⊢[PRAAx] rem (weight r k a j*u) p ≐ rem (weight r k a i*v) p) :
    let c := edge r (fromBlock r k i) (fromBlock r k j)
    Γ ⊢[PRAAx] rem (c*v) p ≐ rem (a*(c*u)) p := by
  dsimp only [edge]
  ipra_cases (lt_or_le (fromBlock r k j) (r+r)) as [low,high] with [hp,ha,e]
  · ipra_rw [cut_before _ _ low]
    ipra_cases (eq_or_ne (succ (fromBlock r k j)) (fromBlock r k i)) as [hit,miss] with [hp,ha,e,low]
    · ipra_rw [eqb_of_eq hit,one_mul,one_mul]
      have w := edge_weight r k a i j low hit
      ipra_rw [w,mul_assoc] at e
      exact SpreadKrylov.cancel_pivot _ _ _ _ hp (PowerResidue.cop_pw hp ha _) e.eqSymm
    · ipra_rw [eqb_of_ne miss,zero_mul,zero_mul,mul_zero]
  · ipra_rw [cut_after _ _ high,zero_mul,zero_mul,mul_zero]

theorem chain_value (p r k s l i j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l s) (hi : Γ ⊢[PRAAx] lt i (dimension r k))
    (hj : Γ ⊢[PRAAx] lt j (dimension r k)) :
    Γ ⊢[PRAAx] cell p (dimension r k) (chainForm p r k s) l i j ≐
      edge r (fromBlock r k i) (fromBlock r k j) := by
  have a := from_block r k i hi
  have b := from_block r k j hj
  have c := chain_entry _ _ _ _ _ _ _ hp hl a.andE₁ b.andE₁
  ipra_rw [a.andE₂,b.andE₂] at c using [subst_cell]
  exact c

#print axioms edge_weight
#print axioms factor_scale
#print axioms chain_value

end Dilation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
