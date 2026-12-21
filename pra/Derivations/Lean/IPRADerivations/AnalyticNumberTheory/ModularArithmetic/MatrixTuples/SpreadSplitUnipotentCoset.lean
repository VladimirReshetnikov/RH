import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitUnipotentInverse

/-! # Right multiplication by a pure rank preserves each right coset -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open SpreadDualVolume (dimension upper)
open SpreadSplit.Dilation (slot)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r k f g h : PTm n}

theorem pure_factor_left (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total q (dimension r k) f))
    (hh : Γ ⊢[PRAAx] lt h (Tuple.total q (dimension r k) f))
    (b : Γ ⊢[PRAAx] pure q r k f h)
    (c : Γ ⊢[PRAAx] pure q r k f (Tuple.move false q (dimension r k) f g h)) :
    Γ ⊢[PRAAx] pure q r k f g := by
  have h0 := Tuple.total_pos (dimension r k) f hq
  have hi := Tuple.move_lt true hq hh h0
  have undo := (Tuple.move_assoc hq hg hh hi).eqTrans
    ((Tuple.move_congr false _ _ _ (.eqRefl g) (Tuple.undo_move true hq hh h0)).eqTrans
      (Tuple.move_units hq hg).andE₂)
  have w := pure_mul hq (Tuple.move_lt false hq hg hh) hi c (pure_inverse hq hh b)
  ipra_rw [undo] at w using [subst_pure]
  exact w

theorem outside_product (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total q (dimension r k) f))
    (hh : Γ ⊢[PRAAx] lt h (Tuple.total q (dimension r k) f))
    (b : Γ ⊢[PRAAx] pure q r k f h)
    (u : Γ ⊢[PRAAx] le (pw q (upper r k*f)) (slot q r k f (Tuple.code q (dimension r k) f g))) :
    Γ ⊢[PRAAx] le (pw q (upper r k*f)) (slot q r k f
      (Tuple.code q (dimension r k) f (Tuple.move false q (dimension r k) f g h))) := by
  ipra_cases lt_or_le (slot q r k f
      (Tuple.code q (dimension r k) f (Tuple.move false q (dimension r k) f g h)))
      (pw q (upper r k*f)) as [hit,miss] with [hq,hg,hh,b,u]
  · have a := pure_factor_left hq hg hh b (pure_of_slot hq hit)
    exact lt_irrefl _ _ (lt_of_lt_of_le (slot_of_pure hq hg a) u)
  exact miss

#print axioms outside_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows
