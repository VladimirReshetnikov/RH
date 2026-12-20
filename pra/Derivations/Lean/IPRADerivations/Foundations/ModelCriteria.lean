import IPRADerivations.Core.Tactic
import IPRADerivations.Foundations.StandardModel.InitialSegment

/-!
# Model criteria for the existence of a derivation

Soundness and completeness characterize derivability of retained sequents.
For the universal closure of a quantifier-free formula, standard truth
settles every assignment of numerals. It remains to handle assignments
with at least one nonstandard coordinate.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.ModelCriteria

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms naturalTerms_sound)
open ModelCompleteness (PRAModel pra_of_models pra_of_models_open)
open NegativeTranslation (Retained)
open scoped Fm

/-- A retained sentence is derivable in iPRA exactly when it holds in every countable model of the
axioms. This combines soundness with completeness. -/
theorem derivable_iff {φ : Fm PTm 0} (r : Retained φ) :
    (([] : List (Fm PTm 0)) ⊢[PRAAx] φ) ↔ ∀ M : PRAModel, M.tm.Holds φ Fin.elim0 :=
  ⟨fun h M => M.sound h Fin.elim0 (fun _ hm => nomatch hm), pra_of_models r⟩

/-- The same for a sequent of retained formulas with free variables. -/
theorem derivable_iff_open {n : ℕ} {Γ : List (Fm PTm n)} {φ : Fm PTm n}
    (rΓ : ∀ ψ ∈ Γ, Retained ψ) (rφ : Retained φ) :
    (Γ ⊢[PRAAx] φ) ↔
      ∀ (M : PRAModel) (e : Fin n → M.V), (∀ ψ ∈ Γ, M.tm.Holds ψ e) → M.tm.Holds φ e :=
  ⟨fun h M e hΓ => M.sound h e hΓ, pra_of_models_open rΓ rφ⟩

/-- A retained sentence that is not derivable fails in some countable model. -/
theorem countermodel {φ : Fm PTm 0} (r : Retained φ)
    (h : ¬(([] : List (Fm PTm 0)) ⊢[PRAAx] φ)) : ∃ M : PRAModel, ¬M.tm.Holds φ Fin.elim0 := by
  by_contra none
  refine h ((derivable_iff r).mpr fun M => ?_)
  by_contra fails
  exact none ⟨M, fails⟩

/-- The universal closure holds exactly when the matrix holds at every assignment. -/
theorem holds_univ {V : Type} (T : TermModel PTm V) {k : ℕ} (φ : Fm PTm k) :
    T.Holds (univ k φ) Fin.elim0 ↔ ∀ e, T.Holds φ e := by
  induction k with
  | zero =>
    exact ⟨fun h e => (Subsingleton.elim (Fin.elim0 : Fin 0 → V) e) ▸ h,
      fun h => h Fin.elim0⟩
  | succ k ih =>
    rw [univ, ih]
    constructor
    · intro h e
      have he : Fin.cases (e 0) (fun i => e i.succ) = e := funext (Fin.cases rfl fun _ => rfl)
      exact he ▸ h (fun i => e i.succ) (e 0)
    · exact fun h e x => h (Fin.cases x e)

/-- Truth at a standard assignment transfers to its numerals in any PRA model. -/
theorem at_numerals {k : ℕ} {φ : Fm PTm k} (q : φ.QF)
    (truth : naturalTerms.Holds (univ k φ) Fin.elim0) (M : PRAModel) (e : Fin k → ℕ) :
    M.tm.Holds φ (fun i => M.numVal (e i)) :=
  (StandardInitialSegment.holds_qf_at_numVals M q e).mpr ((holds_univ naturalTerms φ).mp truth e)

/-- It suffices to check the standard model and the tuples with a nonstandard coordinate. -/
theorem derivable_iff_nonstandard {k : ℕ} {φ : Fm PTm k} (q : φ.QF) :
    (([] : List (Fm PTm 0)) ⊢[PRAAx] univ k φ) ↔
      (naturalTerms.Holds (univ k φ) Fin.elim0 ∧
        ∀ (M : PRAModel) (e : Fin k → M.V), (∃ i, M.Nonstandard (e i)) → M.tm.Holds φ e) := by
  constructor
  · intro h
    refine ⟨naturalTerms_sound h Fin.elim0 (fun _ hm => nomatch hm), fun M e _ => ?_⟩
    exact (holds_univ M.tm φ).mp (M.sound h Fin.elim0 (fun _ hm => nomatch hm)) e
  · rintro ⟨truth, non⟩
    refine closeUniv k (pra_of_models_open (fun _ hm => nomatch hm) (.qf q) ?_)
    intro M e _
    by_cases h : ∃ i, M.Nonstandard (e i)
    · exact non M e h
    have std (i : Fin k) : ∃ n, e i = M.numVal n :=
      (M.standard_or_nonstandard (e i)).resolve_right fun ns => h ⟨i, ns⟩
    choose v hv using std
    rw [show e = fun i => M.numVal (v i) from funext hv]
    exact at_numerals q truth M v

#print axioms derivable_iff
#print axioms derivable_iff_open
#print axioms countermodel
#print axioms holds_univ
#print axioms at_numerals
#print axioms derivable_iff_nonstandard

end LeanProofs.IPRA.Foundations.ModelCriteria
