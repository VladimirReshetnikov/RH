import IPRADerivations.Algebra.DividedPowers.TableDifferential

/-! # Vanishing of a table and its derivative

Taking a derivative loses one row of precision. A zero initial value
recovers the missing row from a vanishing derivative because the
derivative on divided powers simply shifts the table. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

abbrev shorten (c : TableContext Γ) : TableContext Γ := {c with N := pred c.N}

theorem of_table_zero_iff (X : PTm n) :
    ofTable c X = 0 ↔ (Γ ⊢[PRAAx] reduceTable c X ≐ jetZero c.q c.F c.N) := by
  have z : Γ ⊢[PRAAx] reduceTable c (jetZero c.q c.F c.N) ≐ jetZero c.q c.F c.N :=
    jet_act_empty _ _ _ _ _ _
  exact ⟨fun h => ((of_table_eq c).1 h).eqTrans z, fun h => (of_table_eq c).2 (h.eqTrans z.eqSymm)⟩

private theorem act_zero_at {q F R S N u X i : PTm n}
    (h : Γ ⊢[PRAAx] jetAct q F R S N u X ≐ jetZero q F N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] coeffMul q F R S u (entry X i) ≐ coeffZero q F :=
  (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm.eqTrans
    ((entry_congr h (.eqRefl _)).eqTrans (jet_zero_at _ _ _ _ hi))

theorem of_table_zero_vanish (X : PTm n) (h : ofTable (shorten c) X = 0) :
    Γ ⊢[PRAAx] jetVanish c.q c.F c.N (reduceTable c X) (pred c.N) := by
  have eq := (of_table_zero_iff (shorten c) X).1 h
  unfold reduceTable shorten at eq
  unfold jetVanish reduceTable
  ipra_enter [hi,hj] with [eq] using [subst_jetAct,subst_jetZero,subst_coeffUnit]
  exact (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans (act_zero_at eq hj)

theorem of_table_zero_of_slope (X : PTm n) (init : Γ ⊢[PRAAx] entry X zero ≐ coeffZero c.q c.F)
    (h : slope c X = 0) :
    ofTable {c with N := succ c.N} X = 0 := by
  have eq := (of_table_zero_iff c (tableDiff c.N X)).1 h
  unfold reduceTable at eq
  apply (of_table_zero_iff _ _).2
  unfold reduceTable
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [init,eq] using
    [subst_jetAct,subst_jetZero,subst_coeffUnit,subst_tableDiff,subst_entry,subst_coeffZero]
  refine (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_zero_at _ _ _ _ hi).eqSymm)
  ipra_cases (zero_or_succ (var 0 : PTm (n+1))) as [z,s] with [init,eq,hi]
  · ipra_rw [z,init] using [subst_coeffMul,subst_entry]
    exact empty_product _ _ _ _ _
  · have hj := Common.le_of_lt_succ (lt_congr s (.eqRefl _) hi)
    refine (mul_pair_congr _ _ _ _ (.eqRefl _) ?_).eqTrans (act_zero_at eq hj)
    exact (entry_congr (.eqRefl _) s).eqTrans (table_diff_at _ _ _ hj).eqSymm

omit [Coefficients] in
private theorem succ_lt_of_lt_pred {i N : PTm n} (hi : Γ ⊢[PRAAx] lt i (pred N)) :
    Γ ⊢[PRAAx] lt (succ i) N := by
  ipra_cases (zero_or_succ N) as [z,s] with [hi]
  · exact lt_zero_absurd _ (lt_congr (.eqRefl _) ((congrPred z).eqTrans pred_zero) hi)
  · exact le_trans (Common.succ_le_succ hi) (Common.pred_lt (Common.pos_of_succ s))

theorem of_table_diff_zero (X : PTm n) (h : ofTable c X = 0) :
    ofTable (shorten c) (tableDiff c.N X) = 0 := by
  have eq := (of_table_zero_iff c X).1 h
  unfold reduceTable at eq
  apply (of_table_zero_iff _ _).2
  unfold reduceTable shorten
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [eq] using [subst_jetAct,subst_jetZero,subst_coeffUnit,subst_tableDiff]
  have hj := succ_lt_of_lt_pred hi
  refine (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_zero_at _ _ _ _ hi).eqSymm)
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) (table_diff_at _ _ _ (le_of_lt hj))).eqTrans (act_zero_at eq hj)

#print axioms of_table_zero_iff
#print axioms of_table_zero_vanish
#print axioms of_table_zero_of_slope
#print axioms of_table_diff_zero

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
