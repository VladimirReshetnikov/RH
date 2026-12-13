import IPRADerivations.Foundations.ModelCompleteness
import IPRADerivations.Foundations.StandardModel.StandardNumeralEvaluation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalScalarContext

/-!
# Model-theoretic Completeness Endpoints for Ordinary RH, GRH, ERH, and Terminal Scalar Bounds

Connects the countable `PRAModel` completeness theorem of `Foundations.ModelCompleteness` and the
standard numeral evaluator `Foundations.StandardNumeralEvaluation` to the literal `RiemannIPRA`
sentences and the terminal cofinal `nearRow` / `scalarAtCutoff11` bounds.

Proved here:
- `rh_retained`, `grh_retained`, `erh_retained`: `RiemannIPRA.RH`, `GRH`, and `ERH` lie in the
  negative-translation retained fragment `Retained`.
- `rh_of_models`, `grh_of_models`, `erh_of_models`: closed iPRA derivation existence from semantic
  truth across all countable `PRAModel`s.
- `rh_of_nonstandard_models`, `grh_of_nonstandard_models`: closed iPRA derivation existence from
  standard-model truth (`PacketLanguage.value excess ... = 0` on `ℕ`) together with semantic truth
  at nonstandard elements of countable `PRAModel`s.
- `of_model_near_row`, `of_model_scalar_term`: `[G] ⊢[PRAAx] TerminalContext.nearRow s t` from
  semantic satisfaction of `nearRow s t` or existence of a witness term `u : PTm 1` satisfying
  `1 ≤ u` and `scalarAtCutoff11 s t u` in every countable model `(M, x)` satisfying `G`.

Not proved here (remains open):
- Standard-model truth `value excess ... = 0` on `ℕ`.
- Semantic truth of `excess = 0` or existence of scalar witness terms `u` at nonstandard elements
  of arbitrary countable `PRAModel`s.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelScalar

open_ipra
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NegativeTranslation (Retained)
open LeanProofs.IPRA.Foundations.ModelCompleteness
  (PRAModel pra_of_models pra_of_models_open pra_of_nonstandard_and_standard)
open LeanProofs.IPRA.Foundations.StandardNumeralEvaluation (prove_eq_at_numerals)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (holds_atom)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open NearRowsCofinal (cutoffCoordinate)
open ScalarElevenCofinal (scalarAtCutoff11 near_bound_of_scalar11)

private theorem atom_QF {n : ℕ} (f : PR 5) (d H u v t : PTm n) :
    (RHHierarchy.atom f d H u v t).QF := by
  simp [RHHierarchy.atom]

/-- `RiemannIPRA.RH` belongs to `Retained`. -/
theorem rh_retained : Retained RiemannIPRA.RH :=
  .all (.qf (atom_QF _ _ _ _ _ _))

/-- `RiemannIPRA.GRH` belongs to `Retained`. -/
theorem grh_retained : Retained RiemannIPRA.GRH :=
  .all (.all (.qf (atom_QF _ _ _ _ _ _)))

/-- `RiemannIPRA.ERH` belongs to `Retained`. -/
theorem erh_retained : Retained RiemannIPRA.ERH :=
  .all (.all (.all (.all (.all (.qf (atom_QF _ _ _ _ _ _))))))

/-- Existence of a closed iPRA proof of `RiemannIPRA.RH` from truth in all countable `PRAModel`s. -/
theorem rh_of_models (h : ∀ M : PRAModel, M.tm.Holds RiemannIPRA.RH Fin.elim0) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH :=
  pra_of_models rh_retained h

/-- Existence of a closed iPRA proof of `RiemannIPRA.GRH` from truth in all countable `PRAModel`s. -/
theorem grh_of_models (h : ∀ M : PRAModel, M.tm.Holds RiemannIPRA.GRH Fin.elim0) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  pra_of_models grh_retained h

/-- Existence of a closed iPRA proof of `RiemannIPRA.ERH` from truth in all countable `PRAModel`s. -/
theorem erh_of_models (h : ∀ M : PRAModel, M.tm.Holds RiemannIPRA.ERH Fin.elim0) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.ERH :=
  pra_of_models erh_retained h

/-- Ordinary RH in iPRA from standard-model truth together with nonstandard `PRAModel` truth. -/
theorem rh_of_nonstandard_models
    (hStd : ∀ t : ℕ, PacketLanguage.value RiemannIPRA.excess (RiemannIPRA.packetArgs 0 0 0 1 t) = 0)
    (hNon : ∀ (M : PRAModel) (x : M.V), M.Nonstandard x →
      M.tm.Holds
        (RHHierarchy.atom RiemannIPRA.excess PTm.zero PTm.zero PTm.zero (PTm.succ PTm.zero) (Syn.var 0))
        ![x]) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH := by
  let θ : Fm PTm 1 :=
    RHHierarchy.atom RiemannIPRA.excess PTm.zero PTm.zero PTm.zero (PTm.succ PTm.zero) (Syn.var 0)
  refine pra_of_nonstandard_and_standard (θ := θ) (atom_QF _ _ _ _ _ _) (fun k => ?_) hNon
  have hnat : RiemannIPRA.naturalTerms.Holds θ (fun _ : Fin 1 => k) :=
    (holds_atom RiemannIPRA.excess PTm.zero PTm.zero PTm.zero (PTm.succ PTm.zero)
      (Syn.var 0) (fun _ : Fin 1 => k)).mpr (hStd k)
  change RiemannIPRA.termValue _ (fun _ : Fin 1 => k) =
    RiemannIPRA.termValue (PTm.zero : PTm 1) (fun _ : Fin 1 => k) at hnat
  have hprf := prove_eq_at_numerals _ PTm.zero (fun _ : Fin 1 => k) hnat
  have hsub : (fun i : Fin 1 => num ((fun _ : Fin 1 => k) i)) = Syn.inst (num k) := by
    funext i; fin_cases i; rfl
  rwa [hsub] at hprf

/-- Dirichlet GRH in iPRA from standard-model truth together with nonstandard `PRAModel` truth. -/
theorem grh_of_nonstandard_models
    (hStd : ∀ d t : ℕ, PacketLanguage.value RiemannIPRA.excess (RiemannIPRA.packetArgs d 0 0 1 t) = 0)
    (hNon : ∀ (M : PRAModel) (d t : M.V), (M.Nonstandard d ∨ M.Nonstandard t) →
      M.tm.Holds
        (RHHierarchy.atom RiemannIPRA.excess (Syn.var 1) PTm.zero PTm.zero (PTm.succ PTm.zero) (Syn.var 0))
        ![t, d]) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH := by
  refine grh_of_models fun M d t => ?_
  let atom₂ : Fm PTm 2 :=
    RHHierarchy.atom RiemannIPRA.excess (Syn.var 1) PTm.zero PTm.zero (PTm.succ PTm.zero) (Syn.var 0)
  change M.tm.Holds atom₂ (Fin.cases t (Fin.cases d Fin.elim0))
  have he : Fin.cases t (Fin.cases d Fin.elim0) = ![t, d] := by
    funext i; fin_cases i <;> rfl
  rw [he]
  rcases M.standard_or_nonstandard d with ⟨d₀, rfl⟩ | hd
  · rcases M.standard_or_nonstandard t with ⟨t₀, rfl⟩ | ht
    · let lhs : PTm 2 :=
        PTm.app RiemannIPRA.excess
          (Fin.cases (Syn.var 1) (Fin.cases PTm.zero (Fin.cases PTm.zero
            (Fin.cases (PTm.succ PTm.zero) (fun _ => Syn.var 0)))))
      have heq :
          RiemannIPRA.termValue lhs ![t₀, d₀] =
            RiemannIPRA.termValue (PTm.zero : PTm 2) ![t₀, d₀] :=
        (holds_atom RiemannIPRA.excess (Syn.var 1) PTm.zero PTm.zero (PTm.succ PTm.zero)
          (Syn.var 0) ![t₀, d₀]).mpr (hStd d₀ t₀)
      have hprf := prove_eq_at_numerals lhs PTm.zero ![t₀, d₀] heq
      have hsound := M.sound (a := atom₂.subst (fun i : Fin 2 => num ((![t₀, d₀] : Fin 2 → ℕ) i)))
        hprf Fin.elim0 (fun _ hm => False.elim (List.not_mem_nil hm))
      rw [M.tm.holds_subst] at hsound
      have hvec :
          (fun i : Fin 2 => M.tm.eval (num ((![t₀, d₀] : Fin 2 → ℕ) i)) Fin.elim0) =
            ![M.numVal t₀, M.numVal d₀] := by
        funext i; fin_cases i <;> rfl
      rwa [hvec] at hsound
    · exact hNon M (M.numVal d₀) t (Or.inr ht)
  · exact hNon M d t (Or.inl hd)

/-- Derive `TerminalContext.nearRow s t` under `[G]` when `nearRow s t` holds in every countable
`PRAModel` pair `(M, x)` validating `G`. -/
theorem of_model_near_row (s : Inputs) (t : PTm 1) (G : Fm PTm 1) (hG : Retained G)
    (h : ∀ (M : PRAModel) (x : M.V), M.tm.Holds G ![x] → M.tm.Holds (TerminalContext.nearRow s t) ![x]) :
    [G] ⊢[PRAAx] TerminalContext.nearRow s t := by
  refine pra_of_models_open (fun ψ hψ => ?_) (.qf (le_QF _ _)) fun M e he => ?_
  · simp only [List.mem_singleton] at hψ
    exact hψ ▸ hG
  · have hvec : e = ![e 0] := by funext i; fin_cases i; rfl
    have heG : M.tm.Holds G ![e 0] := by
      have h0 := he G List.mem_cons_self
      rwa [hvec] at h0
    rw [hvec]
    exact h M (e 0) heG

/-- Derive `TerminalContext.nearRow s t` under `[G]` when every countable `PRAModel` pair `(M, x)`
validating `G` admits some `1`-variable witness term `u` satisfying `1 ≤ u` and `scalarAtCutoff11 s t u`. -/
theorem of_model_scalar_term (s : Inputs) (t : PTm 1) (G : Fm PTm 1) (hG : Retained G)
    (src : [G] ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : [G] ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (h : ∀ (M : PRAModel) (x : M.V), M.tm.Holds G ![x] →
      ∃ u : PTm 1, M.tm.Holds (le one u) ![x] ∧ M.tm.Holds (scalarAtCutoff11 s t u) ![x]) :
    [G] ⊢[PRAAx] TerminalContext.nearRow s t := by
  refine of_model_near_row s t G hG fun M x hx => ?_
  obtain ⟨u, hu, hsc⟩ := h M x hx
  have prf := near_bound_of_scalar11 s cutoffCoordinate t u
    (Γ := [le one u, scalarAtCutoff11 s t u, G])
    src.andE₁.wk.wk src.andE₂.wk.wk large.wk.wk Prf.hyp0 Prf.hyp1
  exact M.sound prf ![x] fun b hb => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> assumption

#print axioms rh_retained
#print axioms grh_retained
#print axioms erh_retained
#print axioms rh_of_models
#print axioms grh_of_models
#print axioms erh_of_models
#print axioms rh_of_nonstandard_models
#print axioms grh_of_nonstandard_models
#print axioms of_model_near_row
#print axioms of_model_scalar_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelScalar
