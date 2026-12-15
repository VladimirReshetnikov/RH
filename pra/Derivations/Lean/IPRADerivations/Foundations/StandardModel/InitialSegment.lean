import IPRADerivations.Foundations.ModelCompleteness
import IPRADerivations.Foundations.StandardModel.StandardNumeralEvaluation

/-! # Standard numerals form an initial segment of every PRA model -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Foundations.StandardInitialSegment

open_ipra
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.StandardNumeralEvaluation (prove_eq_at_numerals)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open scoped Fm

private theorem succ_ne_zero_in_model (M : PRAModel) (k : ℕ) :
    M.numVal (k + 1) ≠ M.numVal 0 := by
  have prf : ([] : List (Fm PTm 0)) ⊢[PRAAx] (num (k + 1) ≐ num 0) ⟶ Fm.bot := by
    have hax := Prf.ax (n := 0) (Γ := []) PRAAx.succNeZero ![num k]
    simp only [Fm.subst_imp, Fm.subst_eq, Fm.subst_bot, PTm.subst_succ, PTm.subst_zero,
      Syn.subst_var, Matrix.cons_val_zero] at hax
    exact hax
  exact M.sound prf Fin.elim0 (fun _ hm => False.elim (List.not_mem_nil hm))

theorem numVal_injective (M : PRAModel) : Function.Injective M.numVal := by
  intro a b h
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => exact False.elim (succ_ne_zero_in_model M b h.symm)
  | succ a ih =>
    cases b with
    | zero => exact False.elim (succ_ne_zero_in_model M a h)
    | succ b =>
      have prf : ([] : List (Fm PTm 0)) ⊢[PRAAx]
          (num (a + 1) ≐ num (b + 1)) ⟶ (num a ≐ num b) := by
        have hax := Prf.ax (n := 0) (Γ := []) PRAAx.succInj ![num a, num b]
        simp only [Fm.subst_imp, Fm.subst_eq, PTm.subst_succ, Syn.subst_var,
          Matrix.cons_val_zero, Matrix.cons_val_one] at hax
        exact hax
      have hsound := M.sound prf Fin.elim0 (fun _ hm => False.elim (List.not_mem_nil hm))
      exact congrArg Nat.succ (ih (hsound h))

theorem termValue_num {k : ℕ} (m : ℕ) (e : Fin k → ℕ) :
    RiemannIPRA.termValue (num m : PTm k) e = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change PacketLanguage.value PR.succ (fun _ => RiemannIPRA.termValue (num m : PTm k) e) = m + 1
    rw [ih]
    rfl

theorem eval_at_numVals (M : PRAModel) {k : ℕ} (s : PTm k) (e : Fin k → ℕ) :
    M.tm.eval s (fun i => M.numVal (e i)) = M.numVal (RiemannIPRA.termValue s e) := by
  have heq :
      RiemannIPRA.termValue s e =
        RiemannIPRA.termValue (num (RiemannIPRA.termValue s e) : PTm k) e :=
    (termValue_num (RiemannIPRA.termValue s e) e).symm
  have hprf := prove_eq_at_numerals s (num (RiemannIPRA.termValue s e)) e heq
  have hsound := M.sound hprf Fin.elim0 (fun _ hm => False.elim (List.not_mem_nil hm))
  change M.tm.eval (Syn.subst (fun i => num (e i)) s) Fin.elim0 =
      M.tm.eval (Syn.subst (fun i => num (e i)) (num (RiemannIPRA.termValue s e) : PTm k))
        Fin.elim0 at hsound
  rw [M.tm.eval_subst, PTm.subst_num] at hsound
  exact hsound

theorem holds_qf_at_numVals (M : PRAModel) :
    ∀ {k : ℕ} {φ : Fm PTm k}, φ.QF → ∀ e : Fin k → ℕ,
      M.tm.Holds φ (fun i => M.numVal (e i)) ↔ RiemannIPRA.naturalTerms.Holds φ e
  | _, .eq s t, _, e => by
    change M.tm.eval s (fun i => M.numVal (e i)) = M.tm.eval t (fun i => M.numVal (e i)) ↔
      RiemannIPRA.termValue s e = RiemannIPRA.termValue t e
    rw [eval_at_numVals, eval_at_numVals, (numVal_injective M).eq_iff]
  | _, .bot, _, _ => Iff.rfl
  | _, .and _ _, h, e => by
    obtain ⟨h₁, h₂⟩ := h
    exact and_congr (holds_qf_at_numVals M h₁ e) (holds_qf_at_numVals M h₂ e)
  | _, .or _ _, h, e => by
    obtain ⟨h₁, h₂⟩ := h
    exact or_congr (holds_qf_at_numVals M h₁ e) (holds_qf_at_numVals M h₂ e)
  | _, .imp _ _, h, e => by
    obtain ⟨h₁, h₂⟩ := h
    exact imp_congr (holds_qf_at_numVals M h₁ e) (holds_qf_at_numVals M h₂ e)
  | _, .all _, h, _ => False.elim h
  | _, .ex _, h, _ => False.elim h

theorem below_numVal (M : PRAModel) {x : M.V} :
    ∀ {k : ℕ}, M.tm.Holds (lt (Syn.var 0) (num k)) ![x] → ∃ i : ℕ, i < k ∧ x = M.numVal i
  | 0, h => by
    have prf : [lt (Syn.var 0 : PTm 1) (num 0)] ⊢[PRAAx] Fm.bot :=
      le_lt_absurd Fm.bot (zero_le (Syn.var 0)) Prf.hyp0
    exact False.elim (M.sound prf ![x] (by simpa using h))
  | k + 1, h => by
    have prf : [lt (Syn.var 0 : PTm 1) (num (k + 1))] ⊢[PRAAx]
        lt (Syn.var 0 : PTm 1) (num k) ⋎ (Syn.var 0 ≐ num k) :=
      Order.lt_succ_cases (a := Syn.var 0) (b := num k) Prf.hyp0
    rcases M.sound prf ![x] (by simpa using h) with hlt | heq
    · obtain ⟨i, hi, rfl⟩ := below_numVal M hlt
      exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
    · change M.tm.eval (Syn.var 0) ![x] = M.tm.eval (num k : PTm 1) ![x] at heq
      rw [M.tm.eval_var, M.eval_num_one] at heq
      exact ⟨k, Nat.lt_succ_self k, heq⟩

theorem holds_lt_num_of_eval_eq (M : PRAModel) (u : PTm 2) (L₀ : ℕ) (i x : M.V)
    (hu : M.tm.eval u ![i, x] = M.numVal L₀)
    (h : M.tm.Holds (lt (Syn.var 0) u) ![i, x]) :
    M.tm.Holds (lt (Syn.var 0 : PTm 1) (num L₀)) ![i] := by
  have h1 : M.tm.Holds ((lt (Syn.var 0 : PTm 2) (Syn.var 1)).subst
      (Fin.cases (Syn.var 0) (fun _ => u))) ![i, x] := by
    rwa [subst_lt, Syn.subst_var, Syn.subst_var]
  rw [M.tm.holds_subst] at h1
  have hv1 : (fun j : Fin 2 => M.tm.eval (Fin.cases (Syn.var 0 : PTm 2) (fun _ => u) j) ![i, x]) =
      Fin.cases i (fun _ => M.numVal L₀) := by
    funext j
    exact Fin.cases (M.tm.eval_var 0 ![i, x]) (fun _ => hu) j
  rw [hv1] at h1
  have h2 : lt (Syn.var 0 : PTm 1) (num L₀) =
      (lt (Syn.var 0 : PTm 2) (Syn.var 1)).subst (Fin.cases (Syn.var 0) (fun _ => num L₀)) := by
    rw [subst_lt, Syn.subst_var, Syn.subst_var]
    rfl
  rw [h2, M.tm.holds_subst]
  have hv2 : (fun j : Fin 2 => M.tm.eval (Fin.cases (Syn.var 0 : PTm 1) (fun _ => num L₀) j) ![i]) =
      Fin.cases i (fun _ => M.numVal L₀) := by
    funext j
    exact Fin.cases (M.tm.eval_var 0 ![i]) (fun _ => M.eval_num_one L₀ i) j
  rwa [hv2]

#print axioms numVal_injective
#print axioms termValue_num
#print axioms eval_at_numVals
#print axioms holds_qf_at_numVals
#print axioms below_numVal
#print axioms holds_lt_num_of_eval_eq

end LeanProofs.IPRA.Foundations.StandardInitialSegment
