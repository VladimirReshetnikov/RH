import IPRADerivations.Foundations.StandardModel.InitialSegment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHRootGuardExclusion

/-!
# Model-theoretic Completeness Endpoints for Crossed-Root Exclusion (`RiemannIPRA.RH`)

Use the standard initial segment in an arbitrary countable PRA model
to reduce the principal split to two cases. The standard cutoff case
requires exclusion over the natural numbers. The other case requires
exclusion at nonstandard cutoffs. Both exclusions remain hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHRootModelExclusion

open_ipra
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel pra_of_models_open)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open RHEndpointCore (rangeGuards)
open RHEndpointUnit (cutoff unitGuards unitContext)
open RHRootGuardExclusion (roots rootContext RootExclusion rh_of_root_exclusion)
open scoped Fm

export LeanProofs.IPRA.Foundations.StandardInitialSegment
  (numVal_injective termValue_num eval_at_numVals holds_qf_at_numVals below_numVal
   holds_lt_num_of_eval_eq)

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

#print axioms unitGuards_qf
#print axioms rootContext_qf
#print axioms rootExclusion_of_models
#print axioms rootExclusion_of_nonstandard_and_standard
#print axioms rh_of_model_root_exclusion
#print axioms rh_of_nonstandard_root_exclusion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHRootModelExclusion
