import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelSearch

/-! Quantifier-free induction along the values named by terms. The bounded search for a failed step also yields a term, even for a nonstandard endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelHull

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open LeanProofs.IPRA (qfIndUpTo)
open TerminalContext (close Uses)

variable {Γ : List (Fm PTm 1)}

theorem subst_qf {k l : ℕ} {a : Fm PTm k} (h : a.QF) (σ : Fin k → PTm l) :
    (a.subst σ).QF := by
  induction a generalizing l <;> simp_all [Fm.QF]

def next (φ : Fm PTm 2) := φ.subst (Syn.repl (succ (var 0)))

theorem next_at (φ : Fm PTm 2) (i : PTm 1) : (next φ).subst (Syn.inst i) =
    φ.subst (Syn.inst (succ i)) := by
  rw [next,Fm.subst_subst]
  exact congrArg φ.subst (by funext j; fin_cases j <;> rfl)

private theorem enter {a : Fm PTm 2} (h : Γ ⊢[PRAAx] Fm.all a) :
    Γ.map Fm.shift ⊢[PRAAx] a := by
  have d : Γ.map Fm.shift ⊢[PRAAx] Fm.all (a.subst (Syn.up fun i : Fin 1 => var i.succ)) := h.shift
  have e := d.allE (var 0)
  rw [Fm.subst_subst] at e
  have he : (fun j => Syn.subst (Syn.inst (var 0 : PTm 2))
      (Syn.up (fun i : Fin 1 => var i.succ) j)) = var := by
    funext j
    fin_cases j <;> rfl
  rwa [he,Fm.subst_id] at e

private theorem finite (φ : Fm PTm 2) (q : φ.QF) (N : PTm 1) :
    [φ.subst (Syn.inst zero), Fm.all (lt (var 0) (Syn.shift N) ⟶ φ ⟶ next φ)]
      ⊢[PRAAx] φ.subst (Syn.inst N) := by
  refine qfIndUpTo N q Prf.hyp0 ?_
  exact .impI (((enter (a := lt (var 0) (Syn.shift N) ⟶ φ ⟶ next φ) Prf.hyp1).wk.wk.impE Prf.hyp0).impE Prf.hyp1)

theorem term_induction (M : PRAModel) (x : M.V) (φ : Fm PTm 2) (q : φ.QF)
    (base : φ.subst (Syn.inst zero) ∈ theory M x)
    (step : ∀ t : PTm 1, φ.subst (Syn.inst t) ∈ theory M x →
      φ.subst (Syn.inst (succ t)) ∈ theory M x) (N : PTm 1) :
    φ.subst (Syn.inst N) ∈ theory M x := by
  have all := bounded M x (φ ⟶ next φ) ⟨q,subst_qf q _⟩ N (by
    intro i _
    rw [Fm.subst_imp,next_at]
    exact step i)
  exact close (maximal M x) (by simp [Uses,base,all]) (finite φ q N)

#print axioms subst_qf
#print axioms next_at
#print axioms term_induction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelHull
