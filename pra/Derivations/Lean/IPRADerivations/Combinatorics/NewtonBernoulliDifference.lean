import IPRADerivations.Combinatorics.NewtonBernoulli
import IPRADerivations.Combinatorics.StirlingInclusion
import IPRADerivations.Combinatorics.FaceCounts
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mobius.Mobius
import IPRADerivations.Core.FixedSumTactics
import IPRADerivations.Foundations.BoundedInductTactic

/-! # Cancellation of the high Newton rows of a power on a progression

The parity test uses the summation index i, so the two neighboring rows have
the same test. The top summand is handled separately to keep i ≤ j whenever
the ordinary binomial at j is used. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Combinatorics.NewtonBernoulli

open_ipra
open LeanProofs.IPRA.Combinatorics.Binomial (binom)
open LeanProofs.IPRA.Combinatorics.Vandermonde (gb)
open LeanProofs.IPRA.Combinatorics.BinomialSigned
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (rem_par)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem unguard {i j : PTm n} (hi : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] gb j i ≐ binom j i :=
  (congrMul (Stirling.gle_of_le hi) (.eqRefl (binom j i))).eqTrans (one_mul _)

private theorem absorb {i j : PTm n} (hi : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] i * binom (succ j) i + succ j * binom j i ≐ succ j * binom (succ j) i := by
  have top := unguard (le_trans hi (le_succ_self j))
  refine (congrAdd (congrMul (.eqRefl _) top.eqSymm)
    (congrMul (.eqRefl _) (unguard hi).eqSymm)).eqTrans ?_
  exact (StirlingInclusion.gb_absorb j i).eqTrans (congrMul (.eqRefl _) top)

/-- Raising the power once is affine in the two neighboring binomial rows. -/
theorem cell_step (p N k a : PTm n) {j i : PTm n} (hi : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] cell p N (succ k) a (succ j) i + succ j * N * cell p N k a j i ≐
      (a + succ j * N) * cell p N k a (succ j) i := by
  unfold cell
  ipra_rw [pw_succ]
  have e := congrMul (.eqRefl (eqb (par i) p * pw (a + i*N) k * N)) (absorb hi)
  ipra_lc natEq e

private theorem edge (p N k a j : PTm n) :
    Γ ⊢[PRAAx] inst2 cellBody (succ j) (pairT (parameters p N (succ k) a) (succ j)) ≐
      (a + succ j * N) * inst2 cellBody (succ j) (pairT (parameters p N k a) (succ j)) := by
  ipra_rw [cell_at,cell_at]
  unfold cell
  ipra_rw [pw_succ]
  ipra_ring

/-- Each parity satisfies the same recurrence over the natural numbers. -/
theorem row_step (p N k a j : PTm n) :
    Γ ⊢[PRAAx] row p N (succ k) a (succ j) + succ j * N * row p N k a j ≐
      (a + succ j * N) * row p N k a (succ j) := by
  have h : Γ ⊢[PRAAx]
      ap2 (sumF cellBody) (succ j) (pairT (parameters p N (succ k) a) (succ j)) +
        succ j * N * row p N k a j ≐
      (a + succ j * N) * ap2 (sumF cellBody) (succ j) (pairT (parameters p N k a) (succ j)) := by
    unfold row
    ipra_sum_lin_fixed on (succ j) [hi] using [subst_parameters]
    ipra_rw [cell_at,cell_at,cell_at]
    exact cell_step _ _ _ _ (Order.le_of_lt_succ hi)
  unfold row at h ⊢
  refine (congrAdd (sum_succ' cellBody (succ j) _) (.eqRefl _)).eqTrans ?_
  refine .eqTrans ?_ (congrMul (.eqRefl _) (sum_succ' cellBody (succ j) _)).eqSymm
  ipra_lc natEq h + natEq (edge (Γ := Γ) p N k a j)

private theorem zero_cell (p N a j i : PTm n) :
    Γ ⊢[PRAAx] cell p N zero a j i ≐ binom j i * (eqb (rem i two) p * pw one i) := by
  unfold cell
  refine (mul_comm _ _).eqTrans (congrMul (.eqRefl _) ?_)
  exact congrMul (Common.congrEqb (rem_par i).eqSymm (.eqRefl _))
    ((pw_zero _).eqTrans (pw_base_one _).eqSymm)

/-- Constant powers give the same two parity sums on every positive row. -/
theorem row_constant (N a j : PTm n) :
    Γ ⊢[PRAAx] row zero N zero a (succ j) ≐ row one N zero a (succ j) := by
  refine .eqTrans ?_ ((FaceCounts.simplex_euler j).eqTrans (Prf.eqSymm ?_))
  · unfold row E
    ipra_sum_lin_fixed on (succ (succ j)) [_hi] using [subst_parameters]
    refine (cell_at _ _ _ _ _ _).eqTrans (.eqTrans ?_ (cB_at gE _ _ _).eqSymm)
    rw [inst2_gE]
    exact zero_cell _ _ _ _ _
  · unfold row O
    ipra_sum_lin_fixed on (succ (succ j)) [_hi] using [subst_parameters]
    refine (cell_at _ _ _ _ _ _).eqTrans (.eqTrans ?_ (cB_at gO _ _ _).eqSymm)
    rw [inst2_gO]
    exact zero_cell _ _ _ _ _

private theorem cancel_step (N k a j : PTm n)
    (here : Γ ⊢[PRAAx] row zero N k a (succ j) ≐ row one N k a (succ j))
    (prev : Γ ⊢[PRAAx] row zero N k a j ≐ row one N k a j) :
    Γ ⊢[PRAAx] row zero N (succ k) a (succ j) ≐ row one N (succ k) a (succ j) := by
  apply add_right_cancel (c := succ j * N * row zero N k a j)
  refine (row_step zero N k a j).eqTrans ((congrMul (.eqRefl _) here).eqTrans ?_)
  exact (row_step one N k a j).eqSymm.eqTrans (congrAdd (.eqRefl _) (congrMul (.eqRefl _) prev.eqSymm))

private theorem cancel_bounded (N k a J : PTm n) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift J) ⟶ lt (Syn.shift k) (var 0) ⟶
      row zero (Syn.shift N) (Syn.shift k) (Syn.shift a) (var 0) ≐
      row one (Syn.shift N) (Syn.shift k) (Syn.shift a) (var 0)) := by
  ipra_binduct k using [subst_row]
  · ipra_enter [_hj,hk]
    have e := Common.pos_of_one_le hk
    ipra_rw [e] using [subst_row]
    exact row_constant _ _ _
  · ipra_step [ih] using [subst_row]
    ipra_enter [hj,hk] with [ih] using [subst_row,InductTactics.subst_up_shift_raw]
    have e := Common.pos_of_one_le (le_trans (Common.one_le_succ _) (le_of_lt hk))
    have low : _ ⊢[PRAAx] lt (var 1) (pred (var 0)) := Order.le_of_lt_succ (lt_congr (.eqRefl _) e hk)
    have bound := lt_of_lt_of_le (Common.pred_lt e) (le_of_lt hj)
    have high := lt_congr e (.eqRefl _) hj
    ipra_rw [e] using [subst_row]
    apply cancel_step
    · ipra_elim ih at (succ (pred (var 0))) with [high,Order.lt_succ_of_le (le_of_lt low)]
        using [subst_row,InductTactics.subst_inst_shift_raw,InductTactics.subst_up_shift_raw]
    · ipra_elim ih at (pred (var 0)) with [bound,low]
        using [subst_row,InductTactics.subst_inst_shift_raw,InductTactics.subst_up_shift_raw]

/-- Δʲ[(a+iN)ᵏ] vanishes whenever j exceeds k. -/
theorem row_cancel (N a : PTm n) {k j : PTm n} (h : Γ ⊢[PRAAx] lt k j) :
    Γ ⊢[PRAAx] row zero N k a j ≐ row one N k a j := by
  have rows := cancel_bounded (Γ := Γ) N k a (succ j)
  ipra_elim rows at j with [Order.lt_succ_of_le (le_refl j),h] using [subst_row]

#print axioms cell_step
#print axioms row_step
#print axioms row_constant
#print axioms row_cancel

end LeanProofs.IPRA.Combinatorics.NewtonBernoulli
