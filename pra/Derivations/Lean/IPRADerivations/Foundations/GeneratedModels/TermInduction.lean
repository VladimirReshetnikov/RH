import IPRADerivations.Core.ClockedDescent
import IPRADerivations.Foundations.MaximalContexts.Instances
import IPRADerivations.Foundations.MaximalContexts.Search

/-! Quantifier-free induction along the values of unary terms at a point.
Bounded search supplies a term naming any failed step, even below a nonstandard endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Foundations.GeneratedModels.TermHull

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.MaximalContexts (all_of_instances close)

private theorem represent {k : ℕ} (φ : Fm PTm k) (q : φ.QF) :
    ∃ A : BFm k, ∀ (M : PRAModel) (e : Fin k → M.V), M.tm.Holds (formula A) e ↔ M.tm.Holds φ e := by
  induction φ with
  | eq s t => exact ⟨.eq s t,fun _ _ => Iff.rfl⟩
  | bot => exact ⟨.not (.eq zero zero), fun _ _ => ⟨fun h => h rfl,False.elim⟩⟩
  | and a b ha hb =>
    obtain ⟨A,hA⟩ := ha q.1
    obtain ⟨B,hB⟩ := hb q.2
    exact ⟨.and A B,fun M e => and_congr (hA M e) (hB M e)⟩
  | or a b ha hb =>
    obtain ⟨A,hA⟩ := ha q.1
    obtain ⟨B,hB⟩ := hb q.2
    exact ⟨.or A B,fun M e => or_congr (hA M e) (hB M e)⟩
  | imp a b ha hb =>
    obtain ⟨A,hA⟩ := ha q.1
    obtain ⟨B,hB⟩ := hb q.2
    exact ⟨.imp A B,fun M e => imp_congr (hA M e) (hB M e)⟩
  | all | ex => exact False.elim q

theorem bounded (M : PRAModel) (x : M.V) (φ : Fm PTm 2) (q : φ.QF) (N : PTm 1)
    (h : ∀ i : PTm 1, lt i N ∈ theory M x → φ.subst (Syn.inst i) ∈ theory M x) :
    Fm.all (lt (var 0) (Syn.shift N) ⟶ φ) ∈ theory M x := by
  obtain ⟨A,eq⟩ := represent φ q
  have all : formula (.all N A) ∈ theory M x := by
    refine all_of_instances A N (maximal M x) ?_
    intro i hi
    exact (M.tm.holds_subst (formula A) (Syn.inst i) ![x]).mpr
      ((eq M _).mpr ((M.tm.holds_subst φ (Syn.inst i) ![x]).mp (h i hi)))
  intro y hy
  exact (eq M _).mp (all y hy)

/-- For a bounded quantifier with quantifier-free body, the named instances suffice
at any point, even when some elements have no name. -/
theorem bounded_iff (M : PRAModel) (x : M.V) (φ : Fm PTm 2) (q : φ.QF) (N : PTm 1) :
    Fm.all (lt (var 0) (Syn.shift N) ⟶ φ) ∈ theory M x ↔
      ∀ i : PTm 1, lt i N ∈ theory M x → φ.subst (Syn.inst i) ∈ theory M x := by
  refine ⟨fun h i => ?_, bounded M x φ q N⟩
  have inst := all_instance h i
  rw [Fm.subst_imp, subst_lt, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero] at inst
  exact inst

/-- A failed bounded test has a counterexample named by a term. -/
theorem counterexample_iff (M : PRAModel) (x : M.V) (φ : Fm PTm 2) (q : φ.QF) (N : PTm 1) :
    Fm.all (lt (var 0) (Syn.shift N) ⟶ φ) ∉ theory M x ↔
      ∃ i : PTm 1, lt i N ∈ theory M x ∧ φ.subst (Syn.inst i) ∉ theory M x := by
  rw [bounded_iff M x φ q N, not_forall]
  exact exists_congr fun _ => Classical.not_imp

theorem subst_qf {k l : ℕ} {a : Fm PTm k} (h : a.QF) (σ : Fin k → PTm l) :
    (a.subst σ).QF := ClockedDescent.subst_QF' h σ

def next (φ : Fm PTm 2) := φ.subst (Syn.repl (succ (var 0)))

theorem next_at (φ : Fm PTm 2) (i : PTm 1) : (next φ).subst (Syn.inst i) =
    φ.subst (Syn.inst (succ i)) := by
  rw [next,Fm.subst_subst]
  exact congrArg φ.subst (by funext j; fin_cases j <;> rfl)

theorem term_induction (M : PRAModel) (x : M.V) (φ : Fm PTm 2) (q : φ.QF)
    (base : φ.subst (Syn.inst zero) ∈ theory M x)
    (step : ∀ t : PTm 1, φ.subst (Syn.inst t) ∈ theory M x →
      φ.subst (Syn.inst (succ t)) ∈ theory M x) (N : PTm 1) :
    φ.subst (Syn.inst N) ∈ theory M x := by
  have all := bounded M x (φ ⟶ next φ) ⟨q,subst_qf q _⟩ N (by
    intro i _
    rw [Fm.subst_imp,next_at]
    exact step i)
  let stepBelow := Fm.all (lt (var 0) (Syn.shift N) ⟶ φ ⟶ next φ)
  have d : [φ.subst (Syn.inst zero), stepBelow] ⊢[PRAAx] stepBelow := Prf.hyp1
  refine close (maximal M x) (ipra_uses [base, all]) (qfIndUpTo N q Prf.hyp0 ?_)
  exact .impI ((d.allOpen.wk.wk.impE Prf.hyp0).impE Prf.hyp1)

#print axioms bounded
#print axioms bounded_iff
#print axioms counterexample_iff
#print axioms subst_qf
#print axioms next_at
#print axioms term_induction

end LeanProofs.IPRA.Foundations.GeneratedModels.TermHull
