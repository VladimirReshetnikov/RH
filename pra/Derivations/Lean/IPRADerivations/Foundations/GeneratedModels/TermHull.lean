import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! The values of unary terms at a point form a countable PRA model.
Quantifier-free truth is preserved by inclusion. To prove induction in the hull,
replace each parameter by a unary name and apply term induction in the ambient model. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Foundations.GeneratedModels.TermHull

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

variable (M : PRAModel) (x : M.V)

def carrier := { y : M.V // ∃ t : PTm 1, M.tm.eval t ![x] = y }

def name (t : PTm 1) : carrier M x := ⟨M.tm.eval t ![x],t,rfl⟩

def point : carrier M x := ⟨x,var 0,M.tm.eval_var 0 ![x]⟩

private theorem closed {k : ℕ} (s : PTm k) (e : Fin k → carrier M x) :
    ∃ t : PTm 1, M.tm.eval t ![x] = M.tm.eval s (fun i => (e i).val) := by
  choose σ h using fun i => (e i).property
  exact ⟨Syn.subst σ s, (M.tm.eval_subst σ s ![x]).trans (congrArg (M.tm.eval s) (funext h))⟩

def terms : TermModel PTm (carrier M x) where
  eval s e := ⟨_,closed M x s e⟩
  eval_var i _ := Subtype.ext (M.tm.eval_var i _)
  eval_subst σ s _ := Subtype.ext (M.tm.eval_subst σ s _)

theorem eval_inclusion {k : ℕ} (s : PTm k) (e : Fin k → carrier M x) :
    ((terms M x).eval s e).val = M.tm.eval s (fun i => (e i).val) := rfl

theorem truth : ∀ {k : ℕ} {φ : Fm PTm k}, φ.QF → ∀ e : Fin k → carrier M x,
    (terms M x).Holds φ e ↔ M.tm.Holds φ (fun i => (e i).val)
  | _, .eq _ _, _, _ => ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  | _, .bot, _, _ => Iff.rfl
  | _, .and _ _, q, e => and_congr (truth q.1 e) (truth q.2 e)
  | _, .or _ _, q, e => or_congr (truth q.1 e) (truth q.2 e)
  | _, .imp _ _, q, e => imp_congr (truth q.1 e) (truth q.2 e)
  | _, .all _, q, _ => False.elim q
  | _, .ex _, q, _ => False.elim q

theorem point_assignment : (fun i => (![point M x] i).val) = ![x] := by
  funext i
  fin_cases i
  rfl

theorem named {k : ℕ} {a : Fm PTm k} (q : a.QF) (e : Fin k → carrier M x) (σ : Fin k → PTm 1)
    (h : ∀ i, M.tm.eval (σ i) ![x] = (e i).val) :
    a.subst σ ∈ theory M x ↔ (terms M x).Holds a e := by
  change M.tm.Holds (a.subst σ) ![x] ↔ _
  rw [M.tm.holds_subst,truth M x q,funext h]

private theorem specialize {k : ℕ} {φ : Fm PTm (k+1)} (q : φ.QF)
    (e : Fin k → carrier M x) (σ : Fin k → PTm 1) (h : ∀ i, M.tm.eval (σ i) ![x] = (e i).val)
    (i : PTm 1) :
    (φ.subst (Syn.up σ)).subst (Syn.inst i) ∈ theory M x ↔
      (terms M x).Holds φ (Fin.cases (name M x i) e) := by
  rw [Fm.subst_subst]
  refine named M x q _ _ (Fin.cases ?_ fun j => ?_)
  · rfl
  · simpa only [Syn.up_succ,Syn.subst_inst_shift,Fin.cases_succ] using h j

theorem induction_valid {k : ℕ} (φ : Fm PTm (k+1)) (q : φ.QF) (e : Fin k → carrier M x) :
    (terms M x).Holds (φ.subst (Syn.inst zero) ⟶
      Fm.all (φ ⟶ φ.subst (Syn.repl (succ (var 0)))) ⟶ Fm.all φ) e := by
  intro base step y
  choose σ h using fun i => (e i).property
  obtain ⟨N,hn⟩ := y.property
  have hy : y = name M x N := Subtype.ext hn.symm
  rw [hy]
  have atTerm := specialize M x q e σ h
  apply (atTerm N).mp
  apply term_induction M x _ (subst_qf q (Syn.up σ)) _ _ N
  · simpa only [Fm.subst_inst, ConciseIPRA.PTm.subst_zero] using
      (named M x (subst_qf q (Syn.inst zero)) e σ h).mpr base
  · intro i hi
    have s := (specialize M x (subst_qf q (Syn.repl (succ (var 0)))) e σ h i).mpr
      (step (name M x i) ((atTerm i).mp hi))
    rw [Fm.subst_subst,Fm.subst_subst] at s
    rw [Fm.subst_subst]
    convert s using 2
    funext j
    cases j using Fin.cases <;> simp

theorem valid {k : ℕ} {a : Fm PTm k} (ax : PRAAx k a) (e : Fin k → carrier M x) :
    (terms M x).Holds a e := by
  have ambient := M.valid ax (fun i => (e i).val)
  cases ax with
  | ind φ q => exact induction_valid M x φ q e
  | _ => exact (truth M x (by simp [Fm.QF]) e).mpr ambient

def hull : PRAModel where
  V := carrier M x
  nonempty := ⟨point M x⟩
  countable := by unfold carrier; infer_instance
  tm := terms M x
  valid := valid M x

theorem generated : Generated (hull M x) (point M x) := by
  intro y
  obtain ⟨t,ht⟩ := y.property
  refine ⟨t,Subtype.ext ?_⟩
  change M.tm.eval t (fun i => (![point M x] i).val) = y.val
  rwa [point_assignment]

theorem truth_at_point {a : Fm PTm 1} (q : a.QF) :
    (hull M x).tm.Holds a ![point M x] ↔ M.tm.Holds a ![x] := by
  have h := truth M x q ![point M x]
  rw [point_assignment] at h
  exact h

#print axioms eval_inclusion
#print axioms truth
#print axioms named
#print axioms induction_valid
#print axioms valid
#print axioms generated
#print axioms truth_at_point

end LeanProofs.IPRA.Foundations.GeneratedModels.TermHull
