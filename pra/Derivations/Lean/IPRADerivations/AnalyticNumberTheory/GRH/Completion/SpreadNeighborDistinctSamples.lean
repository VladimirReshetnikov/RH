import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborSampleDecoder

/-! Pairwise separation of the represented vectors suffices
for the counted subfamily. The same bounded search applies to
every rank and class, even when their trial counts differ. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborShellSampling

open_ipra
open SpreadNeighborSquareShell (shell subst_shell)
open SpreadNeighborUniqueness (uniqueAt subst_uniqueAt)
open SpreadNeighborRankWeights (Program)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def distinct (T V U : PTm 2) (M N q x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift q) ⟶
    shell T V (Syn.shift M) (Syn.shift N) (inst2 U (var 0) (Syn.shift x)) (Syn.shift x) ⋏
      uniqueAt U (Syn.shift N) one (Syn.shift q) (Syn.shift x) (var 0))

def separated (A : Program) (U Q : PTm 2) (y : PTm n) :=
  Fm.all (lt (var 0) (inst1 A.counts (Syn.shift y)) ⟶
    distinct A.base.forms A.params.targets U (inst1 A.params.forms (Syn.shift y))
      (inst1 A.base.size (Syn.shift y)) (inst2 Q (var 0) (Syn.shift y)) (pairT (var 0) (Syn.shift y)))

ipra_subst distinct [Syn.subst_shift,Syn.shift_subst,subst_shell,subst_uniqueAt]
ipra_subst separated [Syn.subst_shift,Syn.shift_subst,subst_inst1,subst_distinct]

theorem decoded {T V U Q : PTm 2} {dim : PTm 1} {M t y : PTm n}
    (h : Γ ⊢[PRAAx] distinct T V U M (inst1 dim y) (inst2 Q t y) (pairT t y)) :
    Γ ⊢[PRAAx] tests T V U (decoder U Q dim) M (inst1 dim y) (inst2 Q t y) (pairT t y) := by
  refine .allI (.impI ?_)
  have r := h.allOpen.wk.impE Prf.hyp0
  refine .andI r.andE₁ ?_
  simp only [Syn.shift,subst_inst1,subst_inst2,subst_pairT] at r ⊢
  exact recovered Prf.hyp0 r.andE₂

theorem counted {A : Program} {U Q : PTm 2} {y : PTm n}
    (h : Γ ⊢[PRAAx] separated A U Q y) :
    Γ ⊢[PRAAx] trials A U (decoder U Q A.base.size) Q y := by
  refine .allI (.impI ?_)
  exact decoded (h.allOpen.wk.impE Prf.hyp0)

#print axioms counted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborShellSampling
