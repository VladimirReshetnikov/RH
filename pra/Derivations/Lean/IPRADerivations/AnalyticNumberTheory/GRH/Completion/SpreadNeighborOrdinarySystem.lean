import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrdinaryCount

/-! Only the ordinary integral form at each retained class and
the reference diagonal are needed for the exact congruence test.
The positive dimension is supplied by the place count. -/

set_option autoImplicit false
set_option maxHeartbeats 80000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborTraceFamily.Family (subst_diagonal)
open SpreadNeighborIntegral (integral integer subst_integral subst_integer)
open SpreadNeighborBox (system subst_target)
open SpreadNeighborSquareShell (subst_trace)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def integralComponents (A : Program) (Z : Family) (t y : PTm n) :=
  Fm.all (lt (var 0) (inst1 A.params.forms (Syn.shift y)) ⟶
    integral (inst2 Z.ordinary (var 0) (pairT (A.reprAt (Syn.shift t) (Syn.shift y)) (Syn.shift y)))
      (inst1 A.base.size (Syn.shift y)) ⋏
    integer (Z.diagonal (var 0) (sndT (Syn.shift y))))

def integralClasses (A : Program) (Z : Family) (y : PTm n) :=
  Fm.all (lt (var 0) (inst1 A.compact.counts (Syn.shift y)) ⟶
    A.integralComponents Z (var 0) (Syn.shift y))

ipra_subst integralComponents [Syn.shift_subst,Syn.subst_shift,subst_inst1,subst_reprAt,
  subst_integral,subst_integer,subst_diagonal]
ipra_subst integralClasses [Syn.shift_subst,Syn.subst_shift,subst_inst1,subst_integralComponents]

theorem class_system (A : Program) (Z : Family) (t y : PTm n)
    (hn : Γ ⊢[PRAAx] lt zero (inst1 A.base.size y))
    (h : Γ ⊢[PRAAx] A.integralComponents Z t y) :
    Γ ⊢[PRAAx] system (A.ordinaryForms Z) Z.normTargets
      (inst1 A.params.forms y) (inst1 A.base.size y) (pairT t y) := by
  refine .andI hn ?_
  ipra_enter [hj] using [subst_inst1,subst_trace,subst_integral,subst_target]
  have e := h.allOpen.wk.impE hj
  ipra_rw [A.ordinary_forms_at,Z.norm_at] using [subst_integral,subst_target]
  exact .andI e.andE₁ (Z.norm_target _ _ e.andE₂)

theorem positive_size (A : Program) (Z : Family) (hs : A.base.size = Z.size)
    (i x : PTm n) (hf : Γ ⊢[PRAAx] le one (inst1 Z.places x)) :
    Γ ⊢[PRAAx] lt zero (inst1 A.base.size (pairT (succ i) x)) := by
  rw [hs]
  exact le_congr (.eqRefl _) (Z.size_at (succ i) x).eqSymm
    (Common.one_le_mul _ _ (Common.one_le_mul two _ Common.one_le_two hf) (Common.one_le_succ _))

#print axioms class_system
#print axioms positive_size

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
