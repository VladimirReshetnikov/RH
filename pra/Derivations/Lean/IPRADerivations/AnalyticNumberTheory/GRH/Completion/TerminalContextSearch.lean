import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalMaximalContext
import IPRADerivations.Foundations.BoundedSyntax
import IPRADerivations.Core.SearchParameters

/-! Bounded universals have term counterexamples in a maximal
context. The search is over the internal bound and therefore
also applies when no standard numeral dominates that bound. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalContext

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bit_cases bit_subst bounded_reflection bit_zero_iff)
open LeanProofs.IPRA.Search.Finite (mu applyBody search_spec subst_mu)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (A : BFm (n+1)) (B : PTm n)

theorem search_complete (h : Γ ⊢[PRAAx] mu (bit A var) B var ≐ B) :
    Γ ⊢[PRAAx] formula (.all B A) := by
  rw [formula]
  ipra_enter [hi] with [h] using [subst_mu]
  ipra_scope i sh Δ shifting [B]
  have spec := search_spec (Γ := Δ) (bit A var) B' i (fun j => var j.succ)
  have earlier := spec.andE₂.andE₂.impE (le_congr (.eqRefl _) h.eqSymm hi)
  have id : (Fin.cases i (fun j : Fin n => (var j.succ : PTm (n+1)))) = var := by
    funext j
    cases j using Fin.cases <;> simp [i]
  simp only [applyBody,id,Syn.subst_id] at earlier
  have yes := (bit_cases (Γ := Δ) A var).orE
    (.botE _ (earlier.wk.impE Prf.hyp0)) (Prf.hyp0 (φ := bit A var ≐ one))
  simpa only [Fm.subst_id] using (bounded_reflection A var).iffMp yes

theorem search_cases :
    let i := mu (bit A var) B var
    Γ ⊢[PRAAx] formula (.all B A) ⋎ (lt i B ⋏ neg ((formula A).subst (Syn.inst i))) := by
  intro i
  have spec := search_spec (Γ := Γ) (bit A var) B i var
  refine .orE (lt_or_eq_of_le spec.andE₁) (.orI₂ (.andI Prf.hyp0 ?_))
    (.orI₁ (search_complete A B Prf.hyp0))
  have bad := spec.andE₂.andE₁.wk.impE Prf.hyp0
  simp only [applyBody,bit_subst,Syn.subst_var] at bad
  exact (bit_zero_iff A (Syn.inst i)).iffMp bad

theorem all_of_instances {T : Set (Fm PTm n)} (max : Maximal Consistent T)
    (h : ∀ i : PTm n, lt i B ∈ T → (formula A).subst (Syn.inst i) ∈ T) :
    formula (.all B A) ∈ T := by
  rcases split max (close max (Γ := []) (by simp [Uses]) (search_cases A B)) with done | bad
  · exact done
  let i := mu (bit A var) B var
  have use : Uses T [lt i B ⋏ neg ((formula A).subst (Syn.inst i))] := by simp [Uses,bad,i]
  exact False.elim (incompatible max.1 (h _ (close max use Prf.hyp0.andE₁))
    (close max use Prf.hyp0.andE₂))

#print axioms search_complete
#print axioms search_cases
#print axioms all_of_instances

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalContext
