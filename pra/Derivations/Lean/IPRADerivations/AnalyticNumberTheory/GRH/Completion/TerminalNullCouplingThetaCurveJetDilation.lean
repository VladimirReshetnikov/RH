import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveSeriesTwist
import IPRADerivations.Algebra.DividedPowers.TranslatedDilation

/-! # Principal series for the translated curve -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
open Primes (prime)

export LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
  (index_divisible_iff_dilation translated_x_dilation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem curve_series_principal (p k F R S X d a h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    Principal ⟨pw p k, F, R, S, succ d, hq, hF, hR⟩ (curveSeries p k F R S X d a h) :=
  rescaled_principal _ _ _ _ X d _ hq hF hR
    (split_series_initial p k F R S d a h hp hq hF hR)

#print axioms curve_series_principal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
