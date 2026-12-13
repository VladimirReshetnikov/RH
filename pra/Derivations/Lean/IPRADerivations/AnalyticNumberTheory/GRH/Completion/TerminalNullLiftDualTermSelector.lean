import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualWordPositive

/-! Adding a variable selects the predecessor coefficient exactly at the occupied digits. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open MinorSubst (degreeWord)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem eqb_offset (e a b x : PTm n) (add : Γ ⊢[PRAAx] a + x ≐ b) :
    Γ ⊢[PRAAx] eqb (x + e) b ≐ eqb e a := by
  ipra_cases (eq_or_ne e a) as [yes,no] with [add]
  · have h := ((add_comm x e).eqTrans (congrAdd yes (.eqRefl x))).eqTrans add
    exact (eqb_of_eq h).eqTrans (eqb_of_eq yes).eqSymm
  · refine Prf.eqTrans (eqb_of_ne ?_) (eqb_of_ne no).eqSymm
    exact .impI (no.wk.impE (add_right_cancel (((add_comm e x).eqTrans Prf.hyp0).eqTrans add.wk.eqSymm)))

theorem selector_add (d U e b j k : PTm n) (v : Γ ⊢[PRAAx] degreeWord d U e k)
    (w : Γ ⊢[PRAAx] degreeWord d U b (succ k)) (room : Γ ⊢[PRAAx] le (succ k) d)
    (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] eqb (pw (succ d) j + e) b ≐ active d U b j * eqb e (lower d b j) := by
  ipra_cases (zero_or_succ (digitAt d U b j)) as [z,s] with [v,w,room,hj]
  · ipra_rw [active_of_zero d U b j z,zero_mul]
    refine eqb_of_ne (.impI ?_)
    have h := positive_of_add d U e b j k v.wk room.wk hj.wk
      ((add_comm _ _).eqTrans Prf.hyp0)
    exact lt_irrefl zero _ (le_congr (.eqRefl _) z.wk h)
  · have pos := Common.one_le_of_pos s
    ipra_rw [active_of_pos d U b j pos,one_mul]
    exact eqb_offset _ _ _ _ (lower_add d U b j k w room hj pos)

#print axioms selector_add

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
