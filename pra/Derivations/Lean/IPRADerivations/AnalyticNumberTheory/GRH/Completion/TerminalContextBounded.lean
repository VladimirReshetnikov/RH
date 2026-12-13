import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalContextSearch

/-! The bounded quantifiers in the maximal family range over terms.
The internal bound can itself be an arbitrary term. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalContext

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)

variable {n : ℕ}

variable {T : Set (Fm PTm n)} (max : Maximal Consistent T)
include max

theorem and_mem {a b : Fm PTm n} (ha : a ∈ T) (hb : b ∈ T) : (a ⋏ b) ∈ T :=
  close max (Γ := [a,b]) (by simp [Uses,ha,hb]) (.andI Prf.hyp0 Prf.hyp1)

theorem forall_iff (A : BFm (n+1)) (B : PTm n) :
    formula (.all B A) ∈ T ↔ ∀ i : PTm n, lt i B ∈ T → (formula A).subst (Syn.inst i) ∈ T := by
  refine ⟨?_, all_of_instances A B max⟩
  intro h i hi
  refine close max (Γ := [formula (.all B A), lt i B]) (by simp [Uses,h,hi]) ?_
  have all : [formula (.all B A), lt i B] ⊢[PRAAx] formula (.all B A) := Prf.hyp0
  have atI := all.allE i
  simp only [Fm.subst_imp,subst_lt,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] at atI
  exact atI.impE Prf.hyp1

theorem exists_iff (A : BFm (n+1)) (B : PTm n) :
    formula (.ex B A) ∈ T ↔ ∃ i : PTm n, lt i B ∈ T ∧ (formula A).subst (Syn.inst i) ∈ T := by
  constructor
  · intro h
    by_contra no
    have none : formula (.all B (.not A)) ∈ T := by
      refine all_of_instances _ _ max ?_
      intro i hi
      rcases decide_formula max ((formula A).subst (Syn.inst i)) with yes | denied
      · exact (no ⟨i,hi,yes⟩).elim
      rw [formula,subst_neg]
      exact denied
    apply max.1 (Δ := [formula (.ex B A), formula (.all B (.not A))]) (by simp [Uses,h,none])
    have some : [formula (.ex B A), formula (.all B (.not A))] ⊢[PRAAx] formula (.ex B A) := Prf.hyp0
    have all : [formula (.ex B A), formula (.all B (.not A))] ⊢[PRAAx] formula (.all B (.not A)) := Prf.hyp1
    exact some.exE ((all.allOpen.wk.impE Prf.hyp0.andE₁).impE Prf.hyp0.andE₂)
  · rintro ⟨i,hi,yes⟩
    refine close max (Γ := [lt i B, (formula A).subst (Syn.inst i)]) (by simp [Uses,hi,yes]) ?_
    rw [formula]
    apply Prf.exI i
    simp only [Fm.subst_and,subst_lt,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
    exact .andI Prf.hyp0 Prf.hyp1

#print axioms and_mem
#print axioms forall_iff
#print axioms exists_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalContext
