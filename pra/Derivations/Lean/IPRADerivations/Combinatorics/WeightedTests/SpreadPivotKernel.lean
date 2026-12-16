import IPRADerivations.Combinatorics.WeightedTests.SpreadPivotTable

/-! # Count a kernel without supplying a vector or a failure program -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueSingular (rank_drop)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueLine (code)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem searched (K Q : PTm 2) (k s t : PTm n) :
    Γ ⊢[PRAAx] selected (table K Q) K (bad K Q) (inst2 Q zero t) k s (pairT k t) := by
  let q := inst2 Q zero t
  let z := pairT k t
  let a := findPivot K q k s z
  have e := slots (Γ := Γ) q k a
  have hp := (table_at K Q k s t two).eqTrans e.andE₂.andE₂.andE₁
  have hv := (table_at K Q k s t (num 3)).eqTrans e.andE₂.andE₂.andE₂
  have hb := bad_at (Γ := Γ) K Q k s t
  dsimp only [selected]
  refine .impI (.andI ((table_at _ _ _ _ _ _).eqTrans e.andE₁).wk
    (.andI ((table_at _ _ _ _ _ _).eqTrans e.andE₂.andE₁).wk ?_))
  ipra_rw [hp.wk,hv.wk,hb.wk] using [subst_digit,subst_inst2,subst_pairT]
  have h : neg (inst2 (bad K Q) s z ≐ zero) :: Γ ⊢[PRAAx] neg (failed K q k s z ≐ zero) :=
    .impI (Prf.hyp1.impE (hb.wk.wk.eqTrans .hyp0))
  have v := read_found h
  exact .andI v.andE₁ (.andI v.andE₂.andE₁ (.andI v.andE₂.andE₂.andE₁
    (le_trans (Common.monus_le_self _ _) v.andE₂.andE₂.andE₂)))

def stableRows (K : PTm 2) (G q k z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶ stable K (Syn.shift q) (Syn.shift k) (var 0) (Syn.shift z))

ipra_subst stableRows [Syn.shift_subst,Syn.subst_shift]

theorem searched_witnesses {K Q : PTm 2} {G q k t : PTm n}
    (read : Γ ⊢[PRAAx] inst2 Q zero t ≐ q)
    (st : Γ ⊢[PRAAx] stableRows K G q k (pairT k t)) :
    Γ ⊢[PRAAx] witnesses (table K Q) K (bad K Q) G q k (pairT k t) := by
  unfold witnesses
  ipra_enter [hi] with [read] using [subst_stable,subst_selected,subst_inst2]
  have row := st.allOpen.wk.impE hi
  simp only [Syn.shift,subst_pairT] at row
  refine .andI row ?_
  ipra_rw [read.eqSymm] using [subst_selected]
  exact searched _ _ _ _ _

theorem searched_drop {K Q : PTm 2} {G q k t : PTm n}
    (read : Γ ⊢[PRAAx] inst2 Q zero t ≐ q)
    (hq : Γ ⊢[PRAAx] le one q)
    (st : Γ ⊢[PRAAx] stableRows K G q k (pairT k t)) :
    Γ ⊢[PRAAx] rank_drop K (bad K Q) G (pw q k) q (pairT k t) :=
  pivot_drop hq (searched_witnesses read st)

#print axioms searched_drop

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot
