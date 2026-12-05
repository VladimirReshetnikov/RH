import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithElimination

/-! The exact running width is the original width less the number of
live bounded elimination steps. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithEliminationWidth

open_ipra exports
open HeckeColengthPackedMinor (width)
open HeckeColengthSmithElimination (smithAdvance smithElimination subst_smithElimination
  smithStateField subst_smithStateField smith_state_field_at smith_state_field_congr
  smith_elimination_zero smith_elimination_succ)

set_option autoImplicit false
set_option maxHeartbeats 710000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The step's width is precisely the width of the ordered deletion. -/
theorem smith_advance_width (P C p H A m e V : PTm k) :
    Γ ⊢[PRAAx] smithStateField (smithAdvance P C p H A m e V) 1 ≐ m :=
  smith_state_field_at _ m _ _ 1

/-- The state holds original width minus the bounded iteration count. -/
theorem smith_elimination_width (P C p H A n U N : PTm k) :
    Γ ⊢[PRAAx] smithStateField (smithElimination P C p H A n U N) 1 ≐ monus n N := by
  ipra_qfind_upto N with
    (smithStateField (smithElimination (Syn.shift P) (Syn.shift C) (Syn.shift p) (Syn.shift H)
      (Syn.shift A) (Syn.shift n) (Syn.shift U) (var 0)) 1 ≐ monus (Syn.shift n) (var 0))
    [subst_smithStateField]
  · exact (smith_state_field_congr 1 (smith_elimination_zero P C p H A n U)).eqTrans
      ((smith_state_field_at A n zero U 1).eqTrans (monus_zero n).eqSymm)
  · exact ((smith_state_field_congr 1 (smith_elimination_succ _ _ _ _ _ _ _ (var 0))).eqTrans
      (smith_advance_width _ _ _ _ _ _ _ _)).eqTrans
        ((congrPred Prf.hyp1).eqTrans (monus_succ _ (var 0)).eqSymm)

/-- Before the original width is exhausted, the actual active width is positive. -/
theorem smith_elimination_width_positive (P C p H A n U i : PTm k)
    (live : Γ ⊢[PRAAx] lt i n) :
    Γ ⊢[PRAAx] le one (smithStateField (smithElimination P C p H A n U i) 1) :=
  le_congr (.eqRefl one)
    ((smith_elimination_width P C p H A n U i).eqTrans (Common.monus_succ_of_lt live)).eqSymm
    (Order.succ_le_succ (zero_le (monus n (succ i))))

/-- A live active width is the successor of the ordered deletion's width. -/
theorem smith_elimination_width_succ (P C p H A n U i : PTm k)
    (live : Γ ⊢[PRAAx] lt i n) :
    let w := smithStateField (smithElimination P C p H A n U i) 1
    Γ ⊢[PRAAx] w ≐ succ (pred w) :=
  Common.pos_of_one_le (smith_elimination_width_positive P C p H A n U i live)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithEliminationWidth
