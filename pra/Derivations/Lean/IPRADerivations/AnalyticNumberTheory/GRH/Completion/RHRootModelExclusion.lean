import IPRADerivations.Foundations.ModelCompleteness
import IPRADerivations.Foundations.StandardModel.StandardNumeralEvaluation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHRootGuardExclusion

/-!
# Model-theoretic Completeness Endpoints for Crossed-Root Exclusion (`RiemannIPRA.RH`)

Combines `Foundations.ModelCompleteness` and `Foundations.StandardNumeralEvaluation` with
`RHRootGuardExclusion.rh_of_root_exclusion` to reduce existence of a closed iPRA proof of
ordinary `RiemannIPRA.RH` to excluding crossed roots of the principal split in countable models
`PRAModel` (or separating the standard-model exclusion in `ℕ` from nonstandard cutoffs).

Proved here:
- `numVal_injective`, `termValue_num`, `eval_at_numVals`, `holds_qf_at_numVals`, `below_numVal`:
  initial-segment absoluteness of numerals and quantifier-free formulas between `ℕ` and any
  countable `PRAModel`.
- `unitGuards_qf`, `rootContext_qf`: every formula in `rootContext unitContext cutoff y one` is
  quantifier-free.
- `rootExclusion_of_models`, `rh_of_model_root_exclusion`: closed `[] ⊢[PRAAx] RiemannIPRA.RH` from
  contradicting `rootContext` at cutoffs `cutoff` and `two * cutoff` in every countable `PRAModel`.
- `rootExclusion_of_nonstandard_and_standard`, `rh_of_nonstandard_root_exclusion`: closed
  `[] ⊢[PRAAx] RiemannIPRA.RH` from excluding `rootContext` in `ℕ` together with excluding
  `rootContext` at nonstandard cutoffs in countable `PRAModel`s (bounding the root index via
  `below_numVal` whenever `t` is standard).

Not proved here (remains open):
- Exclusion of `rootContext` in the standard natural numbers `ℕ`.
- Exclusion of `rootContext` at nonstandard cutoffs in arbitrary countable `PRAModel`s.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHRootModelExclusion

open_ipra
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel pra_of_models_open)
open LeanProofs.IPRA.Foundations.StandardNumeralEvaluation (prove_eq_at_numerals)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open RHEndpointCore (rangeGuards)
open RHEndpointUnit (cutoff unitGuards unitContext)
open RHRootGuardExclusion (roots rootContext RootExclusion rh_of_root_exclusion)
open scoped Fm

/-! ## Initial-segment absoluteness for `PRAModel` -/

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

private theorem holds_lt_num_of_eval_eq (M : PRAModel) (u : PTm 2) (L₀ : ℕ) (i x : M.V)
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

/-! ## Quantifier-free classification and root-exclusion endpoints -/

theorem unitGuards_qf : unitGuards.QF :=
  ⟨lt_QF _ _, lt_QF _ _⟩

theorem rootContext_qf (y : PTm 1) :
    ∀ ψ ∈ rootContext unitContext cutoff y one, ψ.QF := by
  intro ψ hψ
  dsimp only [rootContext, unitContext, List.map] at hψ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with rfl | rfl | rfl | rfl
  · exact lt_QF _ _
  · trivial
  · exact lt_QF _ _
  · rw [Fm.shift, Fm.subst_and, subst_lt, subst_lt]
    exact ⟨lt_QF _ _, lt_QF _ _⟩

/-- Derive `RootExclusion unitContext cutoff y one` from contradicting `rootContext` across all
countable `PRAModel`s. -/
theorem rootExclusion_of_models (y : PTm 1)
    (h : ∀ (M : PRAModel) (t i : M.V),
      ¬ (∀ ψ ∈ rootContext unitContext cutoff y one, M.tm.Holds ψ ![i, t])) :
    RootExclusion unitContext cutoff y one := by
  refine pra_of_models_open (fun ψ hψ => .qf (rootContext_qf y ψ hψ)) (.qf trivial) ?_
  intro M e he
  have hvec : e = ![e 0, e 1] := by funext j; fin_cases j <;> rfl
  rw [hvec] at he
  exact h M (e 1) (e 0) he

/-- Derive `RootExclusion unitContext cutoff y one` from standard-model exclusion in `ℕ` together
with exclusion at nonstandard cutoffs `t` in countable `PRAModel`s. -/
theorem rootExclusion_of_nonstandard_and_standard (y : PTm 1)
    (hStd : ∀ t₀ i₀ : ℕ,
      ¬ (∀ ψ ∈ rootContext unitContext cutoff y one, RiemannIPRA.naturalTerms.Holds ψ ![i₀, t₀]))
    (hNon : ∀ (M : PRAModel) (t i : M.V), M.Nonstandard t →
      ¬ (∀ ψ ∈ rootContext unitContext cutoff y one, M.tm.Holds ψ ![i, t])) :
    RootExclusion unitContext cutoff y one := by
  refine rootExclusion_of_models y fun M t i hCtx => ?_
  rcases M.standard_or_nonstandard t with ⟨t₀, rfl⟩ | hns
  · have hLen := hCtx _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    let rlen : PTm 1 := length (roots cutoff y one)
    have hEvalLen :
        M.tm.eval (length (Syn.shift (roots cutoff y one))) ![i, M.numVal t₀] =
          M.numVal (RiemannIPRA.termValue rlen ![t₀]) := by
      have hlenShift : length (Syn.shift (roots cutoff y one)) = Syn.shift rlen :=
        (subst_length (fun j : Fin 1 => Syn.var j.succ) (roots cutoff y one)).symm
      rw [hlenShift, Syn.shift, M.tm.eval_subst]
      have hsub : (fun j : Fin 1 => M.tm.eval (Syn.var j.succ) ![i, M.numVal t₀]) =
          fun j : Fin 1 => M.numVal (![t₀] j) := by
        funext j
        exact Fin.cases (M.tm.eval_var 1 ![i, M.numVal t₀]) (fun k => k.elim0) j
      rw [hsub]
      exact eval_at_numVals M rlen ![t₀]
    have hLt := holds_lt_num_of_eval_eq M _ (RiemannIPRA.termValue rlen ![t₀]) i (M.numVal t₀)
      hEvalLen hLen
    obtain ⟨i₀, _, rfl⟩ := below_numVal M hLt
    have hvec : (![M.numVal i₀, M.numVal t₀] : Fin 2 → M.V) = fun j => M.numVal (![i₀, t₀] j) := by
      funext j; fin_cases j <;> rfl
    rw [hvec] at hCtx
    exact hStd t₀ i₀ fun ψ hψ => (holds_qf_at_numVals M (rootContext_qf y ψ hψ) ![i₀, t₀]).mp (hCtx ψ hψ)
  · exact hNon M t i hns hCtx

/-- Closed `[] ⊢[PRAAx] RiemannIPRA.RH` from model-theoretic root exclusion at `cutoff` and
`two * cutoff`. -/
theorem rh_of_model_root_exclusion
    (hN : ∀ (M : PRAModel) (t i : M.V),
      ¬ (∀ ψ ∈ rootContext unitContext cutoff cutoff one, M.tm.Holds ψ ![i, t]))
    (h2N : ∀ (M : PRAModel) (t i : M.V),
      ¬ (∀ ψ ∈ rootContext unitContext cutoff (two * cutoff) one, M.tm.Holds ψ ![i, t])) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH :=
  rh_of_root_exclusion (rootExclusion_of_models cutoff hN) (rootExclusion_of_models (two * cutoff) h2N)

/-- Closed `[] ⊢[PRAAx] RiemannIPRA.RH` from standard-model root exclusion in `ℕ` together with
nonstandard-model root exclusion at `cutoff` and `two * cutoff`. -/
theorem rh_of_nonstandard_root_exclusion
    (hStdN : ∀ t₀ i₀ : ℕ,
      ¬ (∀ ψ ∈ rootContext unitContext cutoff cutoff one, RiemannIPRA.naturalTerms.Holds ψ ![i₀, t₀]))
    (hStd2N : ∀ t₀ i₀ : ℕ,
      ¬ (∀ ψ ∈ rootContext unitContext cutoff (two * cutoff) one, RiemannIPRA.naturalTerms.Holds ψ ![i₀, t₀]))
    (hNonN : ∀ (M : PRAModel) (t i : M.V), M.Nonstandard t →
      ¬ (∀ ψ ∈ rootContext unitContext cutoff cutoff one, M.tm.Holds ψ ![i, t]))
    (hNon2N : ∀ (M : PRAModel) (t i : M.V), M.Nonstandard t →
      ¬ (∀ ψ ∈ rootContext unitContext cutoff (two * cutoff) one, M.tm.Holds ψ ![i, t])) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH :=
  rh_of_root_exclusion
    (rootExclusion_of_nonstandard_and_standard cutoff hStdN hNonN)
    (rootExclusion_of_nonstandard_and_standard (two * cutoff) hStd2N hNon2N)

#print axioms numVal_injective
#print axioms termValue_num
#print axioms eval_at_numVals
#print axioms holds_qf_at_numVals
#print axioms below_numVal
#print axioms unitGuards_qf
#print axioms rootContext_qf
#print axioms rootExclusion_of_models
#print axioms rootExclusion_of_nonstandard_and_standard
#print axioms rh_of_model_root_exclusion
#print axioms rh_of_nonstandard_root_exclusion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHRootModelExclusion
