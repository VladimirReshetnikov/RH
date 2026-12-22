import IPRADerivations.Foundations.DyadicGain
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds

/-!
# Dyadic brackets of positive integer Barnes radii

The bounded ceiling-logarithm search on r+1 supplies the first power
of two strictly above r. Its predecessor gives the left endpoint of
the dyadic interval and preserves any certified lower dyadic threshold.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.BarnesDyadicRadius

open_ipra
open LeanProofs.IPRA.Foundations.DyadicGain (clog clog_succ_bracket le_ell_succ_of_pw_le)
open GaussianCoefficientNameBounds (unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def index (r : PTm n) : PTm n := pred (clog (succ r))

@[simp] theorem subst_index {m : ℕ} (σ : Fin n → PTm m) (r : PTm n) :
    Syn.subst σ (index r) = index (Syn.subst σ r) := by simp [index]

theorem bracket (r : PTm n) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] le (unit (index r)) r ⋏ lt r (unit (succ (index r))) :=
  clog_succ_bracket hr

theorem threshold_le_index (r J : PTm n) (hr : Γ ⊢[PRAAx] le one r)
    (hJ : Γ ⊢[PRAAx] le (unit J) r) : Γ ⊢[PRAAx] le J (index r) :=
  le_ell_succ_of_pw_le hr hJ

theorem actual_Barnes_dyadic_radius_bracket_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      (le one (var 0) ⟶ le (unit (index (var 0))) (var 0) ⋏ lt (var 0) (unit (succ (index (var 0))))) :=
  closeUniv 1 (.impI (bracket _ Prf.hyp0))

theorem actual_Barnes_dyadic_radius_threshold_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
      (le one (var 0) ⟶ le (unit (var 1)) (var 0) ⟶ le (var 1) (index (var 0))) :=
  closeUniv 2 (.impI (.impI (threshold_le_index _ _ Prf.hyp1 Prf.hyp0)))

end LeanProofs.IPRA.Analysis.BarnesDyadicRadius
