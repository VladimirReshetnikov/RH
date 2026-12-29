import IPRADerivations.Core.WeightedFubini
import IPRADerivations.Core.SumTactics

/-! # Linear combinations and transposition of weighted rows

Distribute a common weight across two scaled bodies. For a body
that computes a sum in each row, collect the terms by column. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.WeightedFubini

open_ipra
open LeanProofs.IPRA.SumTactics (inst2_mul)

theorem weighted_linear {Γ : List (Fm PTm 1)} (a c w : PTm 2) (d u v N : PTm 1) :
    Γ ⊢[PRAAx] ap2 (sumF ((Syn.shift d * (Syn.shift u*a + Syn.shift v*c))*w)) N (var 0) ≐
      d * (u * ap2 (sumF (a*w)) N (var 0) + v * ap2 (sumF (c*w)) N (var 0)) := by
  ipra_sum_lin on N [_hi]
  simp only [inst2_vars]
  ipra_ring

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem transpose_of_row (f data w a : PTm 2) (N Q y : PTm n)
    (read : inst2 a (var 0) (Syn.shift y) =
      ap2 (sumF f) (Syn.shift Q) (inst2 data (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] ap2 (sumF (a*w)) N y ≐ columnFirst f data w N Q y := by
  refine Prf.eqTrans ?_ (exchange f data w N Q y)
  refine sum_congr_bounded _ _ _ _ _ (.allImpI ?_)
  rw [shift_pairT,inst2_mul,read]
  exact (mul_comm _ _).eqTrans (row_sum f data w _ _ _).eqSymm

/-- The inner count is a unary expression in the shared parameter. -/
theorem transpose_rows_at (f data w a : PTm 2) (Q : PTm 1) (N y : PTm n)
    (read : ∀ p x : PTm (n+1), inst2 a p x =
      ap2 (sumF f) (Syn.subst (fun _ => x) Q) (inst2 data p x)) :
    Γ ⊢[PRAAx] ap2 (sumF (a*w)) N y ≐
      columnFirst f data w N (Syn.subst (fun _ => y) Q) y := by
  refine transpose_of_row f data w a _ _ _ ?_
  rw [read]
  simp only [Syn.shift,Syn.subst_subst]

theorem transpose_rows {Δ : List (Fm PTm 1)} (f data w : PTm 2) (N Q : PTm 1) :
    Δ ⊢[PRAAx] ap2 (sumF (ap2 (sumF f) (Syn.shift Q) data * w)) N (var 0) ≐
      columnFirst f data w N Q (var 0) := by
  refine transpose_of_row f data w _ _ _ _ ?_
  rw [inst2_shift_var,inst2_shift_var]

#print axioms weighted_linear
#print axioms transpose_rows_at
#print axioms transpose_rows

end LeanProofs.IPRA.WeightedFubini
