import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.SpreadSplitRestriction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitUnipotentCount

/-! # Restriction to the pure unipotent ranks

The layout map enumerates exactly the pure ranks. Outside the
subgroup its reverse slot is at least the length of the layout. -/

set_option autoImplicit false
set_option maxHeartbeats 510000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open SpreadDualVolume (dimension upper subst_dimension subst_upper)
open SpreadSingular (field subst_field)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r k : PTm n}

def pureFrom : PTm 2 :=
  pureIndex (fstT (fstT (var 1))) (fstT (sndT (var 1))) (sndT (sndT (var 1)))
    (sndT (sndT (fstT (var 1)))) (var 0)

def pureTo : PTm 2 :=
  pureSlot (fstT (fstT (var 1))) (fstT (sndT (var 1))) (sndT (sndT (var 1)))
    (sndT (sndT (fstT (var 1)))) (var 0)

theorem pureFrom_at (q r k f i : PTm n) :
    Γ ⊢[PRAAx] inst2 pureFrom i (params q r k f) ≐ pureIndex q r k f i := by
  ipra_eval [pureFrom,params,Tuple.Fixed.params,Tuple.args,subst_pureIndex]

theorem pureTo_at (q r k f i : PTm n) :
    Γ ⊢[PRAAx] inst2 pureTo i (params q r k f) ≐ pureSlot q r k f i := by
  ipra_eval [pureTo,params,Tuple.Fixed.params,Tuple.args,subst_pureSlot]

theorem pure_slots (f : PTm n) (e : Γ ⊢[PRAAx] field q (dimension r k)) :
    Γ ⊢[PRAAx] slots pureFrom pureTo (pw q (upper r k*f)) (Tuple.total q (dimension r k) f)
      (params q r k f) := by
  unfold slots
  refine .andI ?_ ?_
  · ipra_enter [hi] with [e] using [subst_field,subst_dimension,subst_upper,subst_params,
      Tuple.subst_total,pw,subst_ap2]
    ipra_rw [pureFrom_at,pureTo_at] using [subst_inst2]
    have h := pureIndex_spec e hi
    exact .andI h.andE₁ h.andE₂.andE₂
  ipra_enter [hg,hi] with [e] using [subst_field,subst_dimension,subst_upper,subst_params,
    Tuple.subst_total,pw,subst_ap2]
  ipra_rw [pureTo_at] at hi
  ipra_rw [pureTo_at,pureFrom_at] using [subst_inst2]
  exact pureIndex_slot e.andE₁ hg (pure_of_slot e.andE₁ hi)

#print axioms pure_slots

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows
