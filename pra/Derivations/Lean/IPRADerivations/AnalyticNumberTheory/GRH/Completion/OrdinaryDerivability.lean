import IPRADerivations.Foundations.NegativeTranslation
import IPRADerivations.Foundations.BoundedDecision
import IPRADerivations.Foundations.StandardModel.StandardNumeralEvaluation

/-! What suffices for the existence of an iPRA derivation of ordinary RH.

The judgment `Γ ⊢[PRAAx] φ` is a proposition: a Lean proof of
`[] ⊢[PRAAx] RiemannIPRA.RH` states that a derivation exists and need
not exhibit one. This module records, for that sentence, the means
this allows.

* `of_cases`, `of_exists`: a case distinction on any proposition of
  the metatheory, and a parameter that is only known to exist.
* `rh_of_classical`, `rh_of_classical_matrix`: a derivation in
  classical PRA suffices, the sentence being its own negative
  translation.
* `below`: under the truth of the sentence in the standard model, the
  matrix is derivable below every numeral.
* `rh_of_threshold`, `rh_of_eventual`: a derivation of the matrix above
  a natural number that need not be computed, with the truth of the
  instances below it.
* `true_of_derivable`, `derivable_iff`: the truth hypothesis follows
  from the conclusion, so the reduction is an equivalence.

No analytic statement is proved here. The truth of the sentence in the
standard model is a hypothesis: this library does not prove it. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryDerivability

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.NegativeTranslation
  (CPRAAx proof_translation qf_conservative lift_classical trN shift_up_inst)
open LeanProofs.IPRA.Foundations.BoundedDecision (bounded_decide)
open LeanProofs.IPRA.Foundations.StandardNumeralEvaluation (term_value_eq_ev)
open LeanProofs.IPRA.PTm (num)
open scoped Fm

/-- The judgment is a proposition: any case distinction of the metatheory is available. -/
theorem of_cases {n : ℕ} {Γ : List (Fm PTm n)} {φ : Fm PTm n} (P : Prop)
    (yes : P → (Γ ⊢[PRAAx] φ)) (no : ¬P → (Γ ⊢[PRAAx] φ)) : Γ ⊢[PRAAx] φ :=
  Classical.byCases yes no

/-- A parameter of the metatheory may be known only to exist. -/
theorem of_exists {n : ℕ} {Γ : List (Fm PTm n)} {φ : Fm PTm n} {α : Sort _} {P : α → Prop}
    (h : ∃ a, P a) (use : ∀ a, P a → (Γ ⊢[PRAAx] φ)) : Γ ⊢[PRAAx] φ :=
  h.elim use

/-- The term whose vanishing is the matrix of the sentence. -/
def excessAt : PTm 1 :=
  PTm.app RiemannIPRA.excess (Fin.cases PTm.zero (Fin.cases PTm.zero (Fin.cases PTm.zero
    (Fin.cases (PTm.succ PTm.zero) (fun _ => Syn.var 0)))))

/-- The matrix of the sentence, with the argument as the free variable. -/
def matrix : Fm PTm 1 :=
  RHHierarchy.atom RiemannIPRA.excess PTm.zero PTm.zero PTm.zero (PTm.succ PTm.zero) (Syn.var 0)

theorem matrix_eq : matrix = (excessAt ≐ PTm.zero) := rfl

theorem rh_eq : RiemannIPRA.RH = Fm.all matrix := rfl

theorem matrix_QF : matrix.QF := trivial

/-- A derivation of the matrix closes to the sentence. -/
theorem rh_of_matrix (h : ([] : List (Fm PTm 1)) ⊢[PRAAx] matrix) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH :=
  .allI h

/-- The sentence is its own negative translation. -/
theorem trN_RH : trN RiemannIPRA.RH = RiemannIPRA.RH := rfl

/-- A derivation of the sentence in classical PRA gives one in iPRA. -/
theorem rh_of_classical (h : ([] : List (Fm PTm 0)) ⊢[CPRAAx] RiemannIPRA.RH) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH := by
  have t := proof_translation h
  rwa [trN_RH] at t

/-- A derivation of the matrix in classical PRA gives the sentence in iPRA. -/
theorem rh_of_classical_matrix (h : ([] : List (Fm PTm 1)) ⊢[CPRAAx] matrix) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH :=
  rh_of_matrix (qf_conservative matrix_QF h)

/-- The truth of the sentence in the standard model, read at one argument. -/
theorem value_zero (truth : naturalTerms.Holds RiemannIPRA.RH Fin.elim0) (ρ : Fin 1 → ℕ) :
    PTm.ev ρ excessAt = PTm.ev ρ (PTm.zero : PTm 1) := by
  have all : ∀ x, naturalTerms.Holds matrix (Fin.cases x Fin.elim0) := truth
  have h := all (ρ 0)
  have e : (Fin.cases (ρ 0) Fin.elim0 : Fin 1 → ℕ) = ρ := by
    funext i
    refine Fin.cases rfl (fun j => j.elim0) i
  rw [e] at h
  have h' : termValue excessAt ρ = termValue (PTm.zero : PTm 1) ρ := h
  rwa [term_value_eq_ev, term_value_eq_ev] at h'

/-- Under the truth of the sentence the matrix is derivable below every numeral. The bound is a
natural number of the metatheory; the derivation is a case distinction over the numerals up to it. -/
theorem below (truth : naturalTerms.Holds RiemannIPRA.RH Fin.elim0) (B : ℕ)
    {Γ : List (Fm PTm 1)} (h : Γ ⊢[PRAAx] le (Syn.var 0) (num B)) : Γ ⊢[PRAAx] matrix := by
  have d := bounded_decide (m := 1) B excessAt (PTm.zero : PTm 1) (fun ρ _ => value_zero truth ρ)
    (Γ := Γ) Syn.var (fun i => by
      have e : i = 0 := Subsingleton.elim _ _
      rw [e]
      exact h)
  rw [Syn.subst_id, Syn.subst_id] at d
  exact d

/-- The sentence follows from its truth in the standard model and a derivation, in classical PRA, of
the matrix above some natural number. The number is an argument of the metatheory. -/
theorem rh_of_threshold (truth : naturalTerms.Holds RiemannIPRA.RH Fin.elim0) (B : ℕ)
    (large : ([] : List (Fm PTm 1)) ⊢[CPRAAx] le (num B) (Syn.var 0) ⟶ matrix) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH := by
  have qf : (le (num B) (Syn.var 0) ⟶ matrix).QF := ⟨le_QF _ _, matrix_QF⟩
  have large' : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num B) (Syn.var 0) ⟶ matrix :=
    qf_conservative qf large
  refine rh_of_matrix (.orE (le_total (Syn.var 0) (num B)) ?_ ?_)
  · exact below truth B Prf.hyp0
  · exact .impE large'.wk Prf.hyp0

/-- The threshold may be known only to exist. -/
theorem rh_of_eventual (truth : naturalTerms.Holds RiemannIPRA.RH Fin.elim0)
    (large : ∃ B : ℕ, ([] : List (Fm PTm 1)) ⊢[CPRAAx] le (num B) (Syn.var 0) ⟶ matrix) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH :=
  large.elim (fun B h => rh_of_threshold truth B h)

/-- The truth hypothesis is necessary: it follows from derivability by soundness. -/
theorem true_of_derivable (h : ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH) :
    naturalTerms.Holds RiemannIPRA.RH Fin.elim0 :=
  naturalTerms_sound h Fin.elim0 (fun _ hB => nomatch hB)

/-- The sentence is derivable in iPRA exactly when it is true in the standard model and classical PRA
derives its matrix from some numeral on. -/
theorem derivable_iff :
    (([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH) ↔
      (naturalTerms.Holds RiemannIPRA.RH Fin.elim0 ∧
        ∃ B : ℕ, ([] : List (Fm PTm 1)) ⊢[CPRAAx] le (num B) (Syn.var 0) ⟶ matrix) := by
  constructor
  · intro h
    refine ⟨true_of_derivable h, 0, ?_⟩
    have inst : ([] : List (Fm PTm 1)) ⊢[PRAAx] matrix := by
      have a : ([] : List (Fm PTm 1)) ⊢[PRAAx]
          (matrix.subst (Syn.up (fun i => Syn.var i.succ))).subst (Syn.inst (Syn.var 0)) :=
        Prf.allE (Syn.var 0) (Prf.shift h)
      rwa [shift_up_inst] at a
    exact lift_classical (.impI inst.wk)
  · rintro ⟨truth, large⟩
    exact rh_of_eventual truth large

#print axioms rh_of_classical_matrix
#print axioms rh_of_threshold
#print axioms derivable_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryDerivability
