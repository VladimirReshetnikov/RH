import IPRADerivations.Combinatorics.HookProductRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchHookProfile

/-! # Size of the trimmed branching profile

At the end of the last block the quotient is `m-1` and the remainder
is `5r`, so the next row has width zero. Summing the preceding row
widths therefore gives precisely the box count used for the hooks. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Combinatorics.HookProduct (boxes rows_eq_boxes)
open TerminalGainArchLiftDiagrams (subst_laterColumns)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m r : PTm n}

ipra_subst flatRow [quo,rem,subst_laterColumns,subst_reducedHalfGap]

def flatProgram : PTm 2 := flatRow (fstT (var 1)) (sndT (var 1)) (var 0)

theorem flat_program_at (m r i : PTm n) :
    Γ ⊢[PRAAx] inst2 flatProgram i (pairT m r) ≐ flatRow m r i := by
  ipra_eval [flatProgram,subst_flatRow]

theorem flat_last (hr : Γ ⊢[PRAAx] le (num 4) r) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] flatRow m r (pred (m*(num 5*r+one))) ≐ zero := by
  let d := num 5*r+one
  have split : Γ ⊢[PRAAx] pred (m*d) ≐ d*monus m one + num 5*r := by
    refine (congrPred (Prf.eqTrans (congrMul (eq_add_of_le hm) (.eqRefl d)) ?_)).eqTrans (pred_succ _)
    unfold d
    ipra_ring
  have hd : Γ ⊢[PRAAx] d ≐ succ (num 5*r) := (succ_eq_add_one _).eqSymm
  have qr := div_mod_unique_at hd split (le_congr (.eqRefl _) hd.eqSymm (le_refl _))
  have hp : Γ ⊢[PRAAx] lt zero (num 5*r) := by ipra_le! with [hr]
  have low := (congrMonus (.eqRefl _) qr.andE₁).eqTrans (monus_self _)
  have high := eqb_zero_of_gt (lt_congr (.eqRefl _) qr.andE₂.eqSymm hp)
  exact (congrAdd (mul_eq_zero_of_left low) (mul_eq_zero_of_left high)).eqTrans (zero_add _)

theorem flat_total_eq (hr : Γ ⊢[PRAAx] le (num 4) r) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] ap2 (sumF flatProgram) (pred (m*(num 5*r+one))) (pairT m r) ≐
      boxes flatMultiplicity (pred (m*(num 5*r+one))) r := by
  refine rows_eq_boxes _ _ ?_ ((flat_program_at _ _ _).eqTrans (flat_last hr hm))
  ipra_enter [hi] with [hr] using [subst_inst2,subst_pairT]
  exact ipra_chain [flat_program_at _ _ _,flat_gap hr hi,← congrAdd (flat_program_at _ _ _) (.eqRefl _)]

theorem flat_total (hr : Γ ⊢[PRAAx] le (num 4) r) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] le (ap2 (sumF flatProgram) (pred (m*(num 5*r+one))) (pairT m r))
      (boxes flatMultiplicity (pred (m*(num 5*r+one))) r) :=
  le_congr (flat_total_eq hr hm).eqSymm (.eqRefl _) (le_refl _)

#print axioms subst_flatRow
#print axioms flat_program_at
#print axioms flat_last
#print axioms flat_total_eq
#print axioms flat_total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
