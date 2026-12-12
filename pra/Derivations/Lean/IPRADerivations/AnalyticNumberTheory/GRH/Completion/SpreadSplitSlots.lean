import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitAction
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalPartialReindex

/-! Restrict a sum to a list of selected slots. The reverse
index is outside the list precisely at omitted slots. Its
parameter stays fixed as the row of summands varies. -/

set_option autoImplicit false
set_option maxHeartbeats 230000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Analysis
open GaussianRationalPartialReindex (crossed rowSupport columnSupport partial_reindex_sum)
open GaussianRationalPermutationSum (mappedBody inst2_mappedBody)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianTranslatedNonconstant (recode_congr)
open GaussianRationalMonicReconstruction (recode_zero)
open SpreadClassPairing (liftBody lift_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slots (P Q : PTm 2) (V G w : PTm n) :=
  (Fm.all (lt (var 0) (Syn.shift V) ⟶
    let j := inst2 P (var 0) (Syn.shift w)
    lt j (Syn.shift G) ⋏ inst2 Q j (Syn.shift w) ≐ var 0)) ⋏
  (Fm.all (lt (var 0) (Syn.shift G) ⟶
    let i := inst2 Q (var 0) (Syn.shift w)
    lt i (Syn.shift V) ⟶ inst2 P i (Syn.shift w) ≐ var 0))

ipra_subst slots [Syn.subst_shift,Syn.shift_subst]

theorem outward (P Q : PTm 2) (V G w i : PTm n) (h : Γ ⊢[PRAAx] slots P Q V G w)
    (hi : Γ ⊢[PRAAx] lt i V) :
    Γ ⊢[PRAAx] lt (inst2 P i w) G ⋏ inst2 Q (inst2 P i w) w ≐ i := by
  ipra_elim h.andE₁ at i with [hi]

theorem inward (P Q : PTm 2) (V G w j : PTm n) (h : Γ ⊢[PRAAx] slots P Q V G w)
    (hj : Γ ⊢[PRAAx] lt j G) (hi : Γ ⊢[PRAAx] lt (inst2 Q j w) V) :
    Γ ⊢[PRAAx] inst2 P (inst2 Q j w) w ≐ j := by
  ipra_elim h.andE₂ at j with [hj,hi]

def fromList (P : PTm 2) : PTm 2 := inst2 P (var 0) (fstT (var 1))

theorem list_at (P : PTm 2) (i w x : PTm n) :
    Γ ⊢[PRAAx] inst2 (fromList P) i (pairT w x) ≐ inst2 P i w := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT w x] (fromList P) ≐ _
  simp only [fromList,subst_inst2,subst_fstT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrInst2 P (.eqRefl _) (fst_pair _ _)

theorem slot_edges (P Q : PTm 2) (V G w x : PTm n) (h : Γ ⊢[PRAAx] slots P Q V G w) :
    Γ ⊢[PRAAx] crossed (fromList P) (fromList Q) V G (pairT w x) := by
  change Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift V) ⟶
    .all (lt (var 0) (Syn.shift (Syn.shift G)) ⟶
      Fm.iff (inst2 (fromList P) (var 1) (Syn.shift (Syn.shift (pairT w x))) ≐ var 0)
        (inst2 (fromList Q) (var 0) (Syn.shift (Syn.shift (pairT w x))) ≐ var 1)))
  ipra_enter [hi,hj] with [h] using [subst_slots]
  refine .andI ?_ ?_
  · ipra_enter [e] with [hi,h] using [subst_slots]
    have q := (list_at _ _ _ _).eqSymm.eqTrans e
    exact (list_at _ _ _ _).eqTrans ((congrInst2 Q q.eqSymm (.eqRefl _)).eqTrans
      (outward _ _ _ _ _ _ h hi).andE₂)
  · ipra_enter [e] with [hi,hj,h] using [subst_slots]
    have q := (list_at _ _ _ _).eqSymm.eqTrans e
    exact (list_at _ _ _ _).eqTrans ((congrInst2 P q.eqSymm (.eqRefl _)).eqTrans
      (inward _ _ _ _ _ _ h hj (lt_congr q.eqSymm (.eqRefl _) hi)))

#print axioms outward
#print axioms inward
#print axioms slot_edges

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
