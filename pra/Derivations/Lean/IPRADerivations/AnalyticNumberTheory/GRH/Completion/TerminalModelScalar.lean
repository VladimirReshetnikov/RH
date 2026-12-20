import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DirichletModelDerivability
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryModelDerivability
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalScalarContext

/-!
# Countable model criteria for the Riemann sentences and terminal scalar bounds

The sentence criteria specialize the model equivalences for RH, GRH and ERH.
For RH and GRH, the standard part of the criterion is stated as vanishing
of the packet excess on natural numbers. Both this and the nonstandard
condition remain hypotheses.

For the terminal bound, a witness term for `scalarAtCutoff11` in each
countable model satisfying `G` suffices to derive `nearRow` under `G`.
The witness may depend on the model and the value assigned to the variable.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelScalar

open_ipra
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.Foundations.NegativeTranslation (Retained)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel pra_of_models_open)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open NearRowsCofinal (cutoffCoordinate)
open ScalarElevenCofinal (scalarAtCutoff11 near_bound_of_scalar11)

/-- `RiemannIPRA.RH` belongs to `Retained`. -/
theorem rh_retained : Retained RiemannIPRA.RH :=
  HypothesisModelDerivability.rh_retained

/-- `RiemannIPRA.GRH` belongs to `Retained`. -/
theorem grh_retained : Retained RiemannIPRA.GRH :=
  HypothesisModelDerivability.grh_retained

/-- `RiemannIPRA.ERH` belongs to `Retained`. -/
theorem erh_retained : Retained RiemannIPRA.ERH :=
  HypothesisModelDerivability.erh_retained

/-- Existence of a closed iPRA proof of `RiemannIPRA.RH` from truth in all countable `PRAModel`s. -/
theorem rh_of_models (h : ∀ M : PRAModel, M.tm.Holds RiemannIPRA.RH Fin.elim0) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH :=
  HypothesisModelDerivability.rh_iff_models.mpr h

/-- Existence of a closed iPRA proof of `RiemannIPRA.GRH` from truth in all countable `PRAModel`s. -/
theorem grh_of_models (h : ∀ M : PRAModel, M.tm.Holds RiemannIPRA.GRH Fin.elim0) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  HypothesisModelDerivability.grh_iff_models.mpr h

/-- Existence of a closed iPRA proof of `RiemannIPRA.ERH` from truth in all countable `PRAModel`s. -/
theorem erh_of_models (h : ∀ M : PRAModel, M.tm.Holds RiemannIPRA.ERH Fin.elim0) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.ERH :=
  HypothesisModelDerivability.erh_iff_models.mpr h

/-- Ordinary RH in iPRA from standard-model truth together with nonstandard `PRAModel` truth. -/
theorem rh_of_nonstandard_models
    (hStd : ∀ t : ℕ, PacketLanguage.value RiemannIPRA.excess (RiemannIPRA.packetArgs 0 0 0 1 t) = 0)
    (hNon : ∀ (M : PRAModel) (x : M.V), M.Nonstandard x →
      M.tm.Holds
        (RHHierarchy.atom RiemannIPRA.excess PTm.zero PTm.zero PTm.zero (PTm.succ PTm.zero) (Syn.var 0))
        ![x]) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH :=
  OrdinaryModelDerivability.derivable_iff_nonstandard.mpr ⟨RiemannIPRA.rh_reading.mpr hStd, hNon⟩

/-- Dirichlet GRH in iPRA from standard-model truth together with nonstandard `PRAModel` truth. -/
theorem grh_of_nonstandard_models
    (hStd : ∀ d t : ℕ, PacketLanguage.value RiemannIPRA.excess (RiemannIPRA.packetArgs d 0 0 1 t) = 0)
    (hNon : ∀ (M : PRAModel) (d t : M.V), (M.Nonstandard d ∨ M.Nonstandard t) →
      M.tm.Holds
        (RHHierarchy.atom RiemannIPRA.excess (Syn.var 1) PTm.zero PTm.zero (PTm.succ PTm.zero) (Syn.var 0))
        ![t, d]) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  DirichletHypothesisDerivability.derivable_iff_nonstandard.mpr ⟨RiemannIPRA.grh_reading.mpr hStd, hNon⟩

/-- Derive `TerminalContext.nearRow s t` under `[G]` when `nearRow s t` holds in every countable
`PRAModel` pair `(M, x)` validating `G`. -/
theorem of_model_near_row (s : Inputs) (t : PTm 1) (G : Fm PTm 1) (hG : Retained G)
    (h : ∀ (M : PRAModel) (x : M.V), M.tm.Holds G ![x] → M.tm.Holds (TerminalContext.nearRow s t) ![x]) :
    [G] ⊢[PRAAx] TerminalContext.nearRow s t := by
  refine pra_of_models_open (fun _ hψ => (List.mem_singleton.mp hψ) ▸ hG)
    (.qf (le_QF _ _)) fun M e he => ?_
  have hvec : e = ![e 0] := by funext i; fin_cases i; rfl
  rw [hvec] at he ⊢
  exact h M (e 0) (he G List.mem_cons_self)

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
