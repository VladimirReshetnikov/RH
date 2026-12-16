import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLiftIndex
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLiftBound

/-! # The exact criterion for a discriminant bound on a lift -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open PairedDiscriminants (magnitude)
open RationalArgmin (denominator_positive)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J E D δ T : PTm n}

theorem lift_estimate (nz : Γ ⊢[PRAAx] nonzero J)
    (eq : Γ ⊢[PRAAx] indexEquation J D E δ)
    (cap : Γ ⊢[PRAAx] indexCondition J E T) :
    Γ ⊢[PRAAx] le (pw T two * magnitude D) (pw δ two * denominatorOf D) :=
  index_bound nz (denominator_positive E) eq cap

theorem lift_criterion (T : PTm n) (nz : Γ ⊢[PRAAx] nonzero J) (pos : Γ ⊢[PRAAx] le one δ)
    (eq : Γ ⊢[PRAAx] indexEquation J D E δ) :
    let bound := le (pw T two * magnitude D) (pw δ two * denominatorOf D)
    Γ ⊢[PRAAx] (indexCondition J E T ⟶ bound) ⋏ (bound ⟶ indexCondition J E T) :=
  .andI (.impI (lift_estimate nz.wk eq.wk .hyp0))
    (.impI (index_necessary pos.wk (denominator_positive D) eq.wk .hyp0))

#print axioms lift_criterion

end LeanProofs.IPRA.Analysis.RationalMetricGraph
