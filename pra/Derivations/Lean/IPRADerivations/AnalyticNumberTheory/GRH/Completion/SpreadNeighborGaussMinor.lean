import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussComplement

/-! A complementary-coordinate test. Only the omitted columns
require dual polar probes. Saved columns need only an address
in the list J, independently of the arithmetic of the conductor. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Analysis
variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Complement

def column (P : Complement) (A : System) (r i j x : PTm n) :=
  (lt (inst2 P.L j x) r ⟶ (inst2 P.J (inst2 P.L j x) x ≐ j)) ⋏
    (le r (inst2 P.L j x) ⟶
      (rem (P.effect A i j x) (inst1 A.q x) ≐ rem (eqb i j) (inst1 A.q x)))

def row (P : Complement) (A : System) (r i x : PTm n) :=
  Fm.all (lt (var 0) (inst1 A.d (Syn.shift x)) ⟶
    P.column A (Syn.shift r) (Syn.shift i) (var 0) (Syn.shift x))

def minor (P : Complement) (A : System) (r x : PTm n) :=
  Fm.all (lt (var 0) (inst1 A.d (Syn.shift x)) ⟶
    lt (inst2 P.V (var 0) (Syn.shift x)) (A.size (Syn.shift x)) ⋏
    P.row A (Syn.shift r) (var 0) (Syn.shift x))

ipra_subst column [subst_effect]
ipra_subst row [subst_column,Syn.subst_shift,Syn.shift_subst]
ipra_subst minor [System.subst_size,subst_row,Syn.subst_shift,Syn.shift_subst]

private theorem cancel (q a b : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] rem (a+(b+pred q*a)) q ≐ rem b q := by
  have p := Common.pos_of_two_le hq
  refine (congrAp2 remF ?_ (.eqRefl _)).eqTrans (rem_add_mul' (q := a) p)
  ipra_rw [p,pred_succ]
  ipra_ring

theorem cell (P : Complement) (A : System) (r i j x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x)) (h : Γ ⊢[PRAAx] P.column A r i j x) :
    Γ ⊢[PRAAx] rem ((P.program A).cell A r i j x) (inst1 A.q x) ≐
      rem (eqb i j) (inst1 A.q x) := by
  change Γ ⊢[PRAAx] rem (P.effect A i j x+(P.program A).matrix r i j x) (inst1 A.q x) ≐ _
  ipra_rcases lt_or_le (inst2 P.L j x) r as lt | le with [hq,h]
  · ipra_rw [P.kept A _ _ _ _ lt (h.andE₁.impE lt)]
    exact cancel _ _ _ hq
  · ipra_rw [P.skipped A _ _ _ _ le,add_zero]
    exact h.andE₂.impE le

theorem factors (P : Complement) (A : System) (r x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x)) (h : Γ ⊢[PRAAx] P.minor A r x) :
    Γ ⊢[PRAAx] (P.program A).factors A r x := by
  unfold Program.factors
  ipra_enter [hi] with [hq] using [System.subst_size,Program.subst_equation,subst_inst1]
  have t := h.allOpen.wk.impE hi
  refine .andI t.andE₁ ?_
  have a := t.andE₂
  unfold Syn.shift at a
  unfold Program.equation
  ipra_enter [hj] with [hq,a] using [Program.subst_cell,subst_inst1,subst_row]
  refine P.cell A _ _ _ _ hq ?_
  ipra_elim a at (var 0) with [hj] using [row,subst_column,subst_inst1]

end Complement

#print axioms Complement.factors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
