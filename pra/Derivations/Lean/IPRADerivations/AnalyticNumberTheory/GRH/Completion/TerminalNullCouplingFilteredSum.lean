import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFilter
import IPRADerivations.Foundations.FilteredSum

/-! A sum indexed by retained positions equals the sum over the original
indices with rejected terms set to zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem filtered_sum (K f g : PTm 2) (P y x : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift P) ⟶
      inst2 g (var 0) (Syn.shift x) ≐ sg (inst2 K (var 0) (Syn.shift y)) *
        inst2 f (rank K (var 0) (Syn.shift y)) (Syn.shift x))) :
    Γ ⊢[PRAAx] ap2 (sumF f) (rank K P y) x ≐ ap2 (sumF g) P x :=
  Foundations.FilteredSum.filtered_sum K f g P y x x h

#print axioms filtered_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
