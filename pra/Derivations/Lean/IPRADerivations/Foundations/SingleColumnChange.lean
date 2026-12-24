import IPRADerivations.Core.PairedData
import IPRADerivations.Foundations.BlockedSum
import IPRADerivations.Foundations.SingleIndexSums

/-! # A change in one column of consecutive blocks

The differing term can move between blocks. Its contribution to the
flat sum is computed by summing just one difference per block. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.BlockedSum

open_ipra
open SingleIndexSums (agreeExcept sum_single_change)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W r : PTm n}

theorem change_at (f g : PTm 2) (i x y d : PTm n) (hr : Γ ⊢[PRAAx] lt r W)
    (hit : Γ ⊢[PRAAx] inst2 f (W*i+r) x ≐ inst2 g (W*i+r) y + d)
    (off : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift W) ⟶
      neg (var 0 ≐ Syn.shift r) ⟶
      inst2 f (Syn.shift (W*i) + var 0) (Syn.shift x) ≐
        inst2 g (Syn.shift (W*i) + var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] inst2 (blockBody f) i (pairT W x) ≐
      inst2 (blockBody g) i (pairT W y) + d := by
  have h : Γ ⊢[PRAAx] agreeExcept (offB f) (offB g) (pairT (W*i) x) (pairT (W*i) y) W r := by
    refine .allI (.impI (.impI ?_))
    rw [shift_pairT,shift_pairT]
    exact (inst2_offB_pair _ _ _ _).eqTrans
      ((((off.allOpen.wk.impE Prf.hyp0).wk).impE Prf.hyp0).eqTrans (inst2_offB_pair _ _ _ _).eqSymm)
  have total := sum_single_change _ _ _ _ _ _ hr h
  ipra_lc natEq (block_body_at (Γ := Γ) f W x i) - natEq (block_body_at (Γ := Γ) g W y i) +
    natEq total + natEq (inst2_offB_pair (Γ := Γ) f r (W*i) x) -
    natEq (inst2_offB_pair (Γ := Γ) g r (W*i) y) + natEq hit

theorem sum_changes (f g h : PTm 2) (W M x y z K : PTm n)
    (step : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      inst2 (blockBody f) (var 0) (Syn.shift (pairT W x)) ≐
        inst2 (blockBody g) (var 0) (Syn.shift (pairT W y)) +
          Syn.shift K * inst2 h (var 0) (Syn.shift z))) :
    Γ ⊢[PRAAx] ap2 (sumF f) (W*M) x ≐ ap2 (sumF g) (W*M) y + K * ap2 (sumF h) M z := by
  refine (flat_sum_eq_blocks f W M x).eqTrans (Prf.eqTrans
    (PairedSum.sum_scale2_of (blockBody f) (blockBody g) h (K1 := one) (K2 := K)
      (x1 := pairT W y) (x2 := z) ?_) (congrAdd
        ((one_mul _).eqTrans (flat_sum_eq_blocks g W M y).eqSymm) (.eqRefl _)))
  rw [show Syn.shift (one : PTm n) = one from by simp [Syn.shift]]
  exact .allI (.impI ((step.allOpen.wk.impE Prf.hyp0).eqTrans
    (congrAdd (one_mul _).eqSymm (.eqRefl _))))

#print axioms change_at
#print axioms sum_changes

end LeanProofs.IPRA.Foundations.BlockedSum
