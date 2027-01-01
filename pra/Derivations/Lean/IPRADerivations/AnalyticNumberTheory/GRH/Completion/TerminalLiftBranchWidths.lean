import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchBoxes

/-! # Room for the kept columns of the final branch

At the initial rank and each later rank, the entire half-gap fits
in the block of columns. This comparison is independent of the
weight of the place. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open TerminalGainArchLiftDiagrams (initialColumns laterColumns)
open TerminalGainArchRowReserve (finalRank)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem step_room (r : PTm n) (hr : Γ ⊢[PRAAx] le (num 4) r) :
    Γ ⊢[PRAAx] le (succ r + (num 5*r+one)) (pw r (num 8)) := by
  have sq : Γ ⊢[PRAAx] le (num 16) (pw r two) :=
    le_congr (pw_numeral 4 2) (.eqRefl _) (pw_le_pw two hr)
  have cube := le_congr (.eqRefl _) (pw_succ r two).eqSymm (mul_le_mul_right r sq)
  refine le_trans (le_trans ?_ cube) (pw_le_pw_exp (le_trans (by ipra_le!) hr) (by ipra_le!))
  ipra_le! with [hr]

theorem initial_width_pow (k r w : PTm n) (hr : Γ ⊢[PRAAx] le (num 4) r)
    (hk : Γ ⊢[PRAAx] le k (succ r)) :
    Γ ⊢[PRAAx] le (pw r (num 8)) (initialColumns k r w) := by
  let q := quo (finalRank k one r) two
  have hq : Γ ⊢[PRAAx] le q (finalRank k one r) := Division.quo_le_self (.eqRefl two)
  have add := Common.le_add_monus (Γ := Γ) (w+num 3*pw r (num 8)) q
  ipra_le! with [add,hq,hk,step_room r hr] using [initialColumns,q,finalRank]

theorem later_width_pow (r : PTm n) (hr : Γ ⊢[PRAAx] le (num 4) r) :
    Γ ⊢[PRAAx] le (pw r (num 8)) (laterColumns r) := by
  have add := Common.le_add_monus (Γ := Γ) (two*pw r (num 8)) (num 5*r+one)
  ipra_le! with [add,step_room r hr] using [laterColumns]

theorem initial_width (k r w : PTm n) (hr : Γ ⊢[PRAAx] le (num 4) r)
    (hk : Γ ⊢[PRAAx] le k (succ r)) :
    Γ ⊢[PRAAx] le (reducedHalfGap r) (initialColumns k r w) :=
  le_trans (Common.monus_le_self _ _) (initial_width_pow k r w hr hk)

theorem later_width (r : PTm n) (hr : Γ ⊢[PRAAx] le (num 4) r) :
    Γ ⊢[PRAAx] le (reducedHalfGap r) (laterColumns r) :=
  le_trans (Common.monus_le_self _ _) (later_width_pow r hr)

#print axioms step_room
#print axioms initial_width_pow
#print axioms later_width_pow
#print axioms initial_width
#print axioms later_width

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
