import IPRADerivations.Algebra.FiniteSeries.JetEvaluation
import IPRADerivations.Algebra.FiniteSeries.Monomial
import IPRADerivations.Algebra.FiniteSeries.TaylorSingle

/-! # Substituting a jet into a monomial

If the exponent exceeds d, the input table is zero and the order
bound forces the corresponding power to vanish as well. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Analysis.RationalArithmetic (select_zero select_one)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem eval_jet_monomial (q F R S d N Z i H a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F N Z a) (cut : Γ ⊢[PRAAx] le N (a * succ d)) :
    Γ ⊢[PRAAx] evalJet q F R S d N Z (jetMonomial q F (succ d) i H) ≐
      jetAct q F R S N H (jetPower q F R S N Z i) := by
  refine (eval_jet_sequence monomialBody q F R S d N Z (monomialData q F i H)).eqTrans ?_
  refine taylor_single _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR low cut ?_
  ipra_enter [_hj] using [subst_monomialData]
  ipra_scope j sh Δ shifting [i]
  refine (monomial_body _ _ _ _ _).eqTrans ?_
  ipra_cases (eq_or_ne i' j) as [hit,miss]
  · exact (select_one _ _ _ (eqb_of_eq hit)).eqTrans (select_one _ _ _ (eqb_of_eq hit.eqSymm)).eqSymm
  · exact (select_zero _ _ _ (eqb_of_ne miss)).eqTrans
      (select_zero _ _ _ (eqb_of_ne (Order.ne_symm miss))).eqSymm

#print axioms eval_jet_monomial

end LeanProofs.IPRA.Algebra.FiniteSeries
