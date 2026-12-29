import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCharacteristicNewton
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCommonCharacteristic

/-! # Recovering rational power traces from characteristic coefficients

Newton's identity fixes the variation in the direction of the matrix.
Run the variation recurrence backwards, removing one lower trace at
each step. The last multiplier is the leading coefficient one. -/

set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 13500

namespace LeanProofs.IPRA.Analysis.RationalCharacteristicVariation

open_ipra


open RationalAlgebra (add_congr multiply_congr)
open RationalArgmin (subst_rationalEq)
open RationalArithmetic (add_guard subst_add subst_multiply)
open RationalCyclicAction (power power_succ power_zero subst_power sameTraces)
open RationalDivision (add_zero_left cancel_add_right multiply_one_right rationalEq_of_eq)
open RationalMatrixAlgebra (subst_matMul)
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_well_formed)
open RationalNormalForm (normalize_fixed_point wellFormed subst_wellFormed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B m j i : PTm n}

def sameCharacteristic (A B m : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift m)) ⟶
    coeff (Syn.shift A) (Syn.shift m) (var 0) ≐ coeff (Syn.shift B) (Syn.shift m) (var 0))

ipra_subst sameCharacteristic [Syn.subst_shift,Syn.shift_subst,subst_coeff]

theorem sameCharacteristic.at_index (h : Γ ⊢[PRAAx] sameCharacteristic A B m)
    (hi : Γ ⊢[PRAAx] le i m) : Γ ⊢[PRAAx] coeff A m i ≐ coeff B m i := by
  unfold sameCharacteristic at h
  have b := Order.lt_succ_of_le hi
  ipra_specialize h at i as e with [b] using [subst_coeff]
  exact e

theorem sameCharacteristic.of_traces (h : Γ ⊢[PRAAx] sameTraces A B m) :
    Γ ⊢[PRAAx] sameCharacteristic A B m := by
  unfold sameCharacteristic
  ipra_enter [hi] with [h] using [RationalCyclicAction.subst_sameTraces,subst_coeff]
  exact coeff_of_traces h (Order.le_of_lt_succ hi)

def tracePrefix (A B m j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift j) ⟶
    matTrace (power (Syn.shift A) (Syn.shift m) (succ (var 0))) (Syn.shift m) ≐
      matTrace (power (Syn.shift B) (Syn.shift m) (succ (var 0))) (Syn.shift m))

ipra_subst tracePrefix [Syn.subst_shift,Syn.shift_subst,subst_matTrace,subst_power]

private theorem traceAt (h : Γ ⊢[PRAAx] tracePrefix A B m j) (hi : Γ ⊢[PRAAx] lt i j) :
    Γ ⊢[PRAAx] matTrace (power A m (succ i)) m ≐ matTrace (power B m (succ i)) m := by
  unfold tracePrefix at h
  ipra_specialize h at i as t with [hi] using [subst_matTrace,subst_power]
  exact t

private theorem valid (A X : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] wellFormed (value A X m (succ i)) := by
  ipra_rw [value_succ A X hi] using [subst_wellFormed]
  exact add_guard _ _

private theorem start (h : Γ ⊢[PRAAx] sameCharacteristic A B m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] value A (power A m (succ zero)) m (succ j) ≐ value B (power B m (succ zero)) m (succ j) := by
  have b := newton_zero (Γ := Γ) B (j := succ j) hj
  ipra_rw [← sameCharacteristic.at_index (i := succ j) h hj] at b using [subst_add,subst_multiply]
  ipra_rw [power_succ A m zero,power_succ B m zero,power_zero A m,power_zero B m] using [subst_value,subst_matMul]
  exact cancel_add_right ((newton_zero A (j := succ j) hj).eqTrans b.eqSymm)
    (valid _ _ hj) (valid _ _ hj)

private theorem strip (h : Γ ⊢[PRAAx] sameCharacteristic A B m)
    (hj : Γ ⊢[PRAAx] lt j m) (prev : Γ ⊢[PRAAx] tracePrefix A B m j)
    (rj : Γ ⊢[PRAAx] lt i j)
    (ih : Γ ⊢[PRAAx] value A (power A m (succ i)) m (succ (monus j i)) ≐
      value B (power B m (succ i)) m (succ (monus j i))) :
    Γ ⊢[PRAAx] value A (power A m (succ (succ i))) m (succ (monus j (succ i))) ≐
      value B (power B m (succ (succ i))) m (succ (monus j (succ i))) := by
  have b := Common.monus_succ_lt j i rj
  have low := lt_of_lt_of_le b (le_of_lt hj)
  have high : Γ ⊢[PRAAx] lt (succ (monus j (succ i))) m :=
    lt_of_le_of_lt b hj
  ipra_rw [Common.monus_succ_of_lt rj] at ih using [subst_value]
  have e := (value_succ A (power A m (succ i)) high).eqSymm.eqTrans
    (ih.eqTrans (value_succ B (power B m (succ i)) high))
  ipra_rw [traceAt prev rj,sameCharacteristic.at_index h (le_of_lt high)] at e using [subst_add,subst_multiply]
  ipra_rw [power_succ A m (succ i),power_succ B m (succ i)] using [subst_value]
  exact cancel_add_right e (valid _ _ low) (valid _ _ low)

private theorem diagonal_back (h : Γ ⊢[PRAAx] sameCharacteristic A B m)
    (hj : Γ ⊢[PRAAx] lt j m) (prev : Γ ⊢[PRAAx] tracePrefix A B m j)
    (hi : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] value A (power A m (succ i)) m (succ (monus j i)) ≐
      value B (power B m (succ i)) m (succ (monus j i)) := by
  ipra_induct_upto i (trivial) using [subst_value,subst_power]
  · ipra_rw [monus_zero] using [subst_value]
    exact start h hj
  ipra_step [ih,hr] with [h,hj,prev,hi] using [subst_value,subst_power,subst_sameCharacteristic,
    subst_tracePrefix]
  exact strip h hj prev (le_trans hr hi) ih

private theorem leading (A X : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] value A X m (succ zero) ≐ matTrace X m := by
  have norm := normalize_fixed_point _ (matTrace_well_formed (Γ := Γ) X m)
  have last := (multiply_congr (.eqRefl (matTrace X m)) (coeff_zero (Γ := Γ) A m)).eqTrans
    ((multiply_one_right _).eqTrans norm)
  exact ipra_chain [value_succ A X (i := zero) hm,add_congr (value_zero _ _ _) last,
    add_zero_left _,norm]

private theorem extend (h : Γ ⊢[PRAAx] sameCharacteristic A B m)
    (hj : Γ ⊢[PRAAx] lt j m) (prev : Γ ⊢[PRAAx] tracePrefix A B m j) :
    Γ ⊢[PRAAx] tracePrefix A B m (succ j) := by
  have d := diagonal_back h hj prev (le_refl j)
  have pos : Γ ⊢[PRAAx] le one m := le_trans (Common.one_le_succ j) hj
  ipra_rw [monus_self,leading A (power A m (succ j)) pos,leading B (power B m (succ j)) pos] at d using [subst_value]
  unfold tracePrefix
  ipra_enter [hi] with [prev,d] using [subst_tracePrefix,subst_matTrace,subst_power]
  ipra_cases lt_or_eq_of_le (Order.le_of_lt_succ hi) as [low,eq] with [prev,d]
  · exact traceAt prev low
  · ipra_rw [eq] using [subst_matTrace,subst_power]
    exact d

private theorem allTraces (h : Γ ⊢[PRAAx] sameCharacteristic A B m) (hj : Γ ⊢[PRAAx] le j m) :
    Γ ⊢[PRAAx] tracePrefix A B m j := by
  ipra_binduct_upto j using [subst_tracePrefix]
  · unfold tracePrefix
    ipra_enter [hi] using [subst_matTrace,subst_power]
    exact .botE _ (succ_ne_zero (le_antisymm hi (zero_le _)))
  ipra_step [ih,hi] with [h,hj] using [subst_tracePrefix,subst_sameCharacteristic]
  exact extend h (le_trans hi hj) ih

theorem sameCharacteristic.traces (h : Γ ⊢[PRAAx] sameCharacteristic A B m) :
    Γ ⊢[PRAAx] sameTraces A B m := by
  have e := allTraces h (le_refl m)
  exact .allI (.impI (rationalEq_of_eq (e.allOpen.wk.impE .hyp0)))

#print axioms sameCharacteristic.at_index
#print axioms sameCharacteristic.of_traces
#print axioms sameCharacteristic.traces

end LeanProofs.IPRA.Analysis.RationalCharacteristicVariation
