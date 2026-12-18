import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularColumns

/-! The action on a coordinate vector recovers a column.
This also makes the action faithful on bounded tuple words. -/

set_option autoImplicit false
set_option maxHeartbeats 458000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit all_elim all_intro all_cases ex_elim ex_intro ex_least ex_cases one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitBody : PTm 2 := eqb (var 1) (var 0)

def unitVector (p N j : PTm n) := word unitBody p N j

ipra_subst unitVector

theorem unit_lt (p N j : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] lt (unitVector p N j) (pw p N) := below _ _ _ _ hp

theorem unit_digit (p N j k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hk : Γ ⊢[PRAAx] lt k N) : Γ ⊢[PRAAx] digit p (unitVector p N j) k ≐ eqb j k := by
  have e : inst2 unitBody k j = eqb j k := by simp [unitBody,inst2]
  refine (read_word unitBody p N j k hp hk).eqTrans ?_
  rw [e]
  exact (Division.div_mod_of_lt (Common.pos_of_two_le hp)
    (lt_of_le_of_lt (Common.eqb_le_one _ _) hp)).andE₂

theorem delta_at (g : PTm 2) (j k z : PTm n) :
    Γ ⊢[PRAAx] inst2 (dB g) k (pairT j z) ≐ eqb j k * inst2 g k z := by
  rw [inst2_dB]
  ipra_rw [fst_pair,snd_pair] using [subst_inst2]

theorem unit_row (p N a l i j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rowValue p N a l (unitVector p N j) i ≐ cell p N a l i j := by
  let z := pairT i (args p N a l)
  refine Prf.eqTrans ?_ ((sum_delta (rowB entries) (x := z) hj).eqTrans
    ((row_at _ _ _ _).eqTrans (entries_at _ _ _ _ _ _)))
  unfold rowValue z
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [hp] using [subst_rowData,subst_args,subst_unitVector]
  ipra_rw [factor_at,unit_digit _ _ _ _ hp hk,delta_at,row_at,entries_at]
    using [subst_digit,subst_inst2,subst_inst3,subst_cell,subst_unitVector]
  exact mul_comm _ _

theorem act_unit (p N a l j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] act p N a l (unitVector p N j) ≐ column p N a l j := by
  have e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      digit (Syn.shift p) (Syn.shift (act p N a l (unitVector p N j))) (var 0) ≐
      digit (Syn.shift p) (Syn.shift (column p N a l j)) (var 0)) := by
    ipra_enter [hi] with [hp,hj] using [subst_digit,subst_act,subst_unitVector,subst_column]
    refine (act_digit _ _ _ _ _ _ hp hi).eqTrans
      ((congrAp2 remF (unit_row _ _ _ _ _ _ hp hj) (.eqRefl _)).eqTrans ?_)
    refine Prf.eqTrans ?_ (column_digit _ _ _ _ _ _ hp hi).eqSymm
    exact (Division.div_mod_of_lt (Common.pos_of_two_le hp) (Euler.rem_lt hp _)).andE₂
  exact word_ext (le_trans Common.one_le_two hp) (act_lt _ _ _ _ _ hp)
    (column_lt _ _ _ _ _ hp) (e.allOpen.wk.impE .hyp0)

#print axioms unit_digit
#print axioms unit_row
#print axioms act_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
