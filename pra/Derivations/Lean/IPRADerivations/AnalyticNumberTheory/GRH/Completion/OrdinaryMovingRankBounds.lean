import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingFamily
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingRankPrograms
import IPRADerivations.Foundations.GeneratedModels.Projection

/-! # All positive ranks in the ordinary size budget

Use tag i for rank i+1. The tag may depend on the whole generator,
including the new cutoff. All arithmetic data for the level come
from the second projection of the pair (tag, original input). -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 62000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (threeMarks)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation pull)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.ClockedDescent (inst1_congr)

def rankCount (X : PTm 1) := pw X (num 7)

def rankInput (d : PTm 1) := inst1 d (sndT (var 0 : PTm 1))

def rankValue : PTm 1 := succ (fstT (var 0))

def rankLevel (X p q n B D : PTm 1) :=
  rankRows (rankInput X) (rankInput p) (rankInput q) (rankInput n) rankValue
    (rankInput B) (rankInput D)

theorem rankInput_at (d z : PTm 1) :
    inst1 (rankInput d) z = inst1 d (sndT z) := by
  change Syn.subst ![z] (rankInput d) = _
  simp only [rankInput,subst_inst1,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]

theorem rankValue_at (z : PTm 1) : inst1 rankValue z = succ (fstT z) := by
  simp only [inst1,rankValue,PTm.subst_succ,subst_fstT,Syn.subst_var,Matrix.cons_val_zero]

theorem rankLevel_at (X p q n B D z : PTm 1) :
    inst1 (rankLevel X p q n B D) z =
      rankRows (inst1 X (sndT z)) (inst1 p (sndT z)) (inst1 q (sndT z)) (inst1 n (sndT z))
        (succ (fstT z)) (inst1 B (sndT z)) (inst1 D (sndT z)) := by
  change Syn.subst ![z] (rankLevel X p q n B D) = _
  simp only [rankLevel,subst_rankRows,rankInput,rankValue,subst_inst1,
    PTm.subst_succ,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]

private theorem rank_cap {Γ : List (Fm PTm 1)} {i X y : PTm 1}
    (hi : Γ ⊢[PRAAx] lt i (inst1 (rankCount X) y)) :
    Γ ⊢[PRAAx] le (succ (fstT (pairT i y))) (pw (inst1 X (sndT (pairT i y))) (num 7)) := by
  have e := inst1_congr (rankCount X) (snd_pair (Γ := Γ) i y)
  have h := le_congr (congrSucc (fst_pair i y).eqSymm) e.eqSymm hi
  simpa only [inst1,rankCount,pw,subst_ap2,PTm.subst_num] using h

theorem family_of_rank_data {M : PRAModel} {x : M.V} {d X p q n A B C D : PTm 1}
    (y : PTm 1) (h : rankData d X p q n A B C D ∈ theory M (M.tm.eval y ![x])) :
    FamilyBounds M x (.rows threeMarks) (rankInput d) (rankInput X) rankValue
      (rankLevel X p q n B D) (inst1 (rankCount X) y) y := by
  intro i hi
  let z := pairT i y
  have e : M.tm.eval (sndT z) ![x] = M.tm.eval y ![x] :=
    of_derivation (M := M) (x := x) .nil (snd_pair i y)
  rw [← e] at h
  have data := (pull M x (sndT z) _).mpr h
  rw [subst_rankData] at data
  refine ⟨inst1 p (sndT z)*inst1 q (sndT z)*inst1 n (sndT z),?_⟩
  rw [rankInput_at,rankInput_at,rankValue_at,rankLevel_at]
  ipra_derive [hi,data]
  exact rank_bounds data (Order.lt_succ_of_le (zero_le _)) (rank_cap hi)

#print axioms rankInput_at
#print axioms rankValue_at
#print axioms rankLevel_at
#print axioms family_of_rank_data

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
