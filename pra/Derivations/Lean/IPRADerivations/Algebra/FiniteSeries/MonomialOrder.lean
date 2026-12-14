import IPRADerivations.Algebra.FiniteSeries.MonomialProduct
import IPRADerivations.Algebra.FiniteSeries.UpperBound
import IPRADerivations.Algebra.FiniteSeries.PowerCutoff

/-! # Order and upper support of monomials and their powers -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_monomial_vanish (q F N e V : PTm n) :
    Γ ⊢[PRAAx] jetVanish q F N (jetMonomial q F N e V) e := by
  unfold jetVanish
  ipra_enter [hi,lt] using [subst_jetMonomial]
  exact jet_monomial_miss _ _ _ _ _ _ hi (.impI ((Common.ne_of_lt lt).wk.impE (.eqSymm .hyp0)))

theorem jet_monomial_bound (q F N e V b : PTm n) (small : Γ ⊢[PRAAx] lt e b) :
    Γ ⊢[PRAAx] jetBound q F N (jetMonomial q F N e V) b := by
  unfold jetBound
  ipra_enter [hi,le] with [small] using [subst_jetMonomial]
  exact jet_monomial_miss _ _ _ _ _ _ hi (Common.ne_of_lt (lt_of_lt_of_le small le))

theorem jet_monomial_power_bound (q F R S N e V m b : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (small : Γ ⊢[PRAAx] lt (e*m) b) :
    Γ ⊢[PRAAx] jetBound q F N (jetPower q F R S N (jetMonomial q F N e V) m) b := by
  ipra_rw [jet_monomial_power _ _ _ _ _ _ _ _ hq] using [subst_jetBound]
  exact jet_monomial_bound _ _ _ _ _ _ small

theorem jet_linear_square_bound (q F R S N V : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetBound q F N (jetPower q F R S N (jetMonomial q F N one V) two)
      (one+one+one) := by
  refine jet_monomial_power_bound _ _ _ _ _ _ _ _ _ hq ?_
  exact le_congr (by ipra_ring) (by ipra_ring) (le_refl (succ two))

#print axioms jet_monomial_vanish
#print axioms jet_monomial_bound
#print axioms jet_monomial_power_bound
#print axioms jet_linear_square_bound

end LeanProofs.IPRA.Algebra.FiniteSeries
