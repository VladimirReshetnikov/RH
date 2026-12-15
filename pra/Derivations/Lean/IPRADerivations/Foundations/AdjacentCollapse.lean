import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Foundations.RuntimeAdjacentPermutationSwap
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.MultiSums

/-! # Collapsing two consecutive positions and comparing radix weights -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.AdjacentCollapse

open_ipra
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (tau tau_left tau_right tau_other tau_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The column ordinal `j` with `k + 1` replaced by `k`. -/
def lower (k j : PTm n) : PTm n := sel (eqb j (succ k)) k j

ipra_subst lower [sel]

theorem lower_congr {k k' j j' : PTm n} (hk : Γ ⊢[PRAAx] k ≐ k') (hj : Γ ⊢[PRAAx] j ≐ j') :
    Γ ⊢[PRAAx] lower k j ≐ lower k' j' := by ipra_congr (lower (var 0) (var 1) : PTm 2) with [hk, hj]

theorem lower_at (k : PTm n) : Γ ⊢[PRAAx] lower k (succ k) ≐ k := sel_one (eqb_of_eq (.eqRefl _))

theorem lower_other (k j : PTm n) (h : Γ ⊢[PRAAx] neg (j ≐ succ k)) : Γ ⊢[PRAAx] lower k j ≐ j :=
  sel_zero (eqb_of_ne h)

/-- Exchanging `k` and `k + 1` before lowering does not change the lowered ordinal. -/
theorem lower_tau (k i : PTm n) : Γ ⊢[PRAAx] lower k (tau k i) ≐ lower k i :=
  let below : Γ ⊢[PRAAx] neg (k ≐ succ k) := Common.ne_of_lt (le_refl (succ k))
  .orE (eq_or_ne i k)
    ((lower_congr (.eqRefl k) ((tau_congr (.eqRefl k) Prf.hyp0).eqTrans (tau_left k))).eqTrans
      ((lower_at k).eqTrans ((lower_other k k below.wk).eqSymm.eqTrans
        (lower_congr (.eqRefl k) Prf.hyp0.eqSymm))))
    (.orE (eq_or_ne i (succ k))
      ((lower_congr (.eqRefl k) ((tau_congr (.eqRefl k) Prf.hyp0).eqTrans (tau_right k))).eqTrans
        ((lower_other k k below.wk.wk).eqTrans ((lower_at k).eqSymm.eqTrans
          (lower_congr (.eqRefl k) Prf.hyp0.eqSymm))))
      (lower_congr (.eqRefl k) (tau_other k i Prf.hyp1 Prf.hyp0)))

theorem label_powers_ordered (b a k : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) :
    Γ ⊢[PRAAx] le (pw b (pairT a k)) (pw b (pairT a (succ k))) :=
  pw_le_pw_exp (le_congr (.eqRefl _) hb.eqSymm (Common.one_le_succ (pred b)))
    (pairT_mono (le_refl a) (le_succ_self k))

theorem power_step (b k : PTm n) (hb : Γ ⊢[PRAAx] le two b) : Γ ⊢[PRAAx] lt (pw b k) (pw b (succ k)) := by
  have step := Order.mul_lt_mul_left (pw_one_le (le_trans Common.one_le_two hb) k) hb
  exact lt_congr (Common.mul_one_right (pw b k)) (pw_succ b k).eqSymm step

#print axioms lower_tau
#print axioms label_powers_ordered
#print axioms power_step

end LeanProofs.IPRA.Foundations.AdjacentCollapse
