import IPRADerivations.Foundations.ModelCompleteness

/-! Henkin completion with the constant of index zero reserved for the input. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalHenkin

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness

theorem extend (T : Set (Fm CTm 0)) (ok : ConsistentC T)
    (bd : ∀ ψ ∈ T, maxConstFm ψ ≤ 1) :
    ∃ S : Set (Fm CTm 0), T ⊆ S ∧ Maximal ConsistentC S ∧
      ∀ ψ : Fm CTm 1, Fm.ex ψ ∈ S → ∃ t : CTm 0, ψ.subst (Syn.inst t) ∈ S :=
  henkin_extend T ok bd

#print axioms extend

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalHenkin
