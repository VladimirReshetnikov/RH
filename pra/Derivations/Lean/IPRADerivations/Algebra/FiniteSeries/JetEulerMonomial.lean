import IPRADerivations.Algebra.FiniteSeries.JetEuler
import IPRADerivations.Algebra.FiniteSeries.Indeterminate
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar

/-! # Monomials are eigenvectors for the Euler operator -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_weights_monomial (w : PTm 2) (q F N t i V : PTm n) :
    Γ ⊢[PRAAx] jetWeights w q F N t (jetMonomial q F N i V) ≐
      jetMonomial q F N i (coeffScale q F (inst2 w i t) V) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hm] using [subst_jetWeights,subst_jetMonomial,subst_inst2]
  ipra_scope m sh Δ shifting [i]
  refine (jet_weights_at _ _ _ _ _ _ _ hm).eqTrans ?_
  ipra_cases (eq_or_ne i' m) as [yes,no] with [hm]
  · refine (scalar_right_congr _ _ _ (jet_monomial_hit _ _ _ _ _ _ hm yes)).eqTrans ?_
    refine Prf.eqTrans ?_ (jet_monomial_hit _ _ _ _ _ _ hm yes).eqSymm
    ipra_rw [yes] using [subst_coeffScale,subst_inst2]
  · exact (scalar_right_congr _ _ _ (jet_monomial_miss _ _ _ _ _ _ hm no)).eqTrans
      ((scalar_zero_vec _ _ _).eqTrans (jet_monomial_miss _ _ _ _ _ _ hm no).eqSymm)

theorem jet_euler_monomial_at (q F N i V : PTm n) :
    Γ ⊢[PRAAx] jetEuler q F N (jetMonomial q F N i V) ≐
      jetMonomial q F N i (coeffScale q F i V) :=
  jet_weights_monomial (var 0) _ _ _ zero _ _

theorem jet_euler_indeterminate (q F R S N : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetEuler q F N (indeterminateJet q F R S N) ≐ indeterminateJet q F R S N :=
  (jet_euler_monomial_at _ _ _ _ _).eqTrans
    (jet_monomial_congr _ _ _ (.eqRefl _) (coeff_unit_one _ _ _ _ hq hF hR))

#print axioms jet_weights_monomial
#print axioms jet_euler_monomial_at
#print axioms jet_euler_indeterminate

end LeanProofs.IPRA.Algebra.FiniteSeries
