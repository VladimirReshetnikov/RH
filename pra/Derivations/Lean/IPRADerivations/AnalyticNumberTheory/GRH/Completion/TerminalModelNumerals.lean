import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHRootModelExclusion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelGuard

/-! When a numeral generates the model, every element is a numeral.
Surjectivity then gives agreement with the natural numbers even
for formulas with unbounded quantifiers. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelNumerals

open_ipra
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms termValue)
open RHRootModelExclusion (eval_at_numVals numVal_injective)
open TerminalModelGuard (theory)

def Generated (M : PRAModel) (x : M.V) : Prop :=
  ∀ y : M.V, ∃ t : PTm 1, M.tm.eval t ![x] = y

theorem numeral_surjective (M : PRAModel) (k : ℕ) (h : Generated M (M.numVal k)) :
    Function.Surjective M.numVal := by
  intro y
  obtain ⟨t,ht⟩ := h y
  refine ⟨termValue t ![k], (eval_at_numVals M t ![k]).symm.trans ?_⟩
  have e : (fun j : Fin 1 => M.numVal ((![k] : Fin 1 → ℕ) j)) = ![M.numVal k] := by
    funext j
    fin_cases j
    rfl
  rwa [e]

private theorem cases_numVal (M : PRAModel) {n : ℕ} (a : ℕ) (e : Fin n → ℕ) :
    Fin.cases (M.numVal a) (fun j => M.numVal (e j)) =
      fun j => M.numVal (Fin.cases a e j) := by
  funext j
  exact Fin.cases rfl (fun _ => rfl) j

theorem holds_at_numerals (M : PRAModel) (hs : Function.Surjective M.numVal)
    {n : ℕ} (φ : Fm PTm n) (e : Fin n → ℕ) :
    M.tm.Holds φ (fun i => M.numVal (e i)) ↔ naturalTerms.Holds φ e := by
  induction φ with
  | eq s t =>
    change M.tm.eval s (fun i => M.numVal (e i)) = M.tm.eval t (fun i => M.numVal (e i)) ↔
      termValue s e = termValue t e
    rw [eval_at_numVals,eval_at_numVals,(numVal_injective M).eq_iff]
  | bot => exact Iff.rfl
  | and _ _ ih jh => exact and_congr (ih e) (jh e)
  | or _ _ ih jh => exact or_congr (ih e) (jh e)
  | imp _ _ ih jh => exact imp_congr (ih e) (jh e)
  | all ψ ih =>
    simp only [TermModel.Holds]
    refine hs.forall.trans (forall_congr' fun a => ?_)
    rw [cases_numVal]
    exact ih (Fin.cases a e)
  | ex ψ ih =>
    simp only [TermModel.Holds]
    refine hs.exists.trans (exists_congr fun a => ?_)
    rw [cases_numVal]
    exact ih (Fin.cases a e)

def numeralTheory (k : ℕ) : Set (Fm PTm 1) := {φ | naturalTerms.Holds φ ![k]}

theorem theory_of_generated (M : PRAModel) (x : M.V) (k : ℕ)
    (h : Generated M x) (hx : x = M.numVal k) : theory M x = numeralTheory k := by
  subst x
  apply Set.ext
  intro φ
  have e : (fun j : Fin 1 => M.numVal ((![k] : Fin 1 → ℕ) j)) = ![M.numVal k] := by
    funext j
    fin_cases j
    rfl
  have a := holds_at_numerals M (numeral_surjective M k h) φ ![k]
  rw [e] at a
  exact a

#print axioms numeral_surjective
#print axioms holds_at_numerals
#print axioms theory_of_generated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelNumerals
