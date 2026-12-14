import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveDigits
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveRow

/-! # The reduced curve equations determine the exponent

For either branch the digit count gives a common cutoff. The resulting
gap series depends on the form and curve data alone, so the exponent
is independent of the chosen solution for the parameter. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem equations_gap_series (s : CurveBranch) (p F R S d L M h C X Y E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (guard : Γ ⊢[PRAAx] s.guard p) (hd : Γ ⊢[PRAAx] le one d)
    (data : Γ ⊢[PRAAx] s.equations p F R S d L M h C X Y E) :
    let t := curveLast p d
    Γ ⊢[PRAAx] E ≐ gapSeries p F R S (wordLength d L) (networkForm p F R S d L M h)
      (s.gaps t) (s.table p F R S t C X) (s.count t) d := by
  have bounds := (curve_digits p d hp hd).andE₂
  cases s with
  | inert =>
    exact inert_form_gaps p F R S d L M h C X Y E _ hp hF hR bounds.andE₁ bounds.andE₂ data
  | ramified =>
    exact ramified_form_gaps p F R S d L M h C X Y E _ hp hF hR bounds.andE₁ bounds.andE₂ guard data

theorem equations_unique (s : CurveBranch) (p F R S d L M h C X Y E Y' E' : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (guard : Γ ⊢[PRAAx] s.guard p) (hd : Γ ⊢[PRAAx] le one d)
    (data : Γ ⊢[PRAAx] s.equations p F R S d L M h C X Y E)
    (data' : Γ ⊢[PRAAx] s.equations p F R S d L M h C X Y' E') :
    Γ ⊢[PRAAx] E ≐ E' :=
  (equations_gap_series s p F R S d L M h C X Y E hp hF hR guard hd data).eqTrans
    (equations_gap_series s p F R S d L M h C X Y' E' hp hF hR guard hd data').eqSymm

#print axioms equations_gap_series
#print axioms equations_unique

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
