import IPRADerivations.Algebra.FiniteSeries.MonomialUnit
import IPRADerivations.Algebra.FiniteSeries.Indeterminate
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers
import IPRADerivations.Foundations.SequenceEntries

/-! # Scaling a monomial and its powers -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_scale_monomial (q F N a i V : PTm n) :
    Γ ⊢[PRAAx] jetScale q F N a (jetMonomial q F N i V) ≐
      jetMonomial q F N i (coeffScale q F a V) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hm] using [subst_jetScale,subst_jetMonomial,subst_coeffScale]
  ipra_scope m sh Δ shifting [i]
  refine (jet_scale_at _ _ _ _ _ _ hm).eqTrans ?_
  ipra_cases (eq_or_ne i' m) as [yes,no] with [hm]
  · exact (scalar_right_congr _ _ _ (jet_monomial_hit _ _ _ _ _ _ hm yes)).eqTrans
      (jet_monomial_hit _ _ _ _ _ _ hm yes).eqSymm
  · exact (scalar_right_congr _ _ _ (jet_monomial_miss _ _ _ _ _ _ hm no)).eqTrans
      ((scalar_zero_vec _ _ _).eqTrans (jet_monomial_miss _ _ _ _ _ _ hm no).eqSymm)

theorem jet_scaled_monomial_power (q F R S N a i V j r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let U := coeffUnit q F R S
    let Z := jetMonomial q F N i V
    Γ ⊢[PRAAx] jetScale q F N a
      (jetAct q F R S N (coeffPower q F R S U r) (jetPower q F R S N Z j)) ≐
      jetMonomial q F N (i*j) (coeffScale q F a (coeffPower q F R S V j)) := by
  have pos := le_trans Common.one_le_two hq
  dsimp only
  ipra_rw [coeff_unit_power _ _ _ _ _ hq hF hR,jet_monomial_power _ _ _ _ _ _ _ _ pos,
    jet_act_monomial _ _ _ _ _ _ _ _ pos,coeff_power_unit _ _ _ _ _ _ hq hF hR]
    using [subst_jetScale,subst_jetAct,subst_jetMonomial]
  exact jet_scale_monomial _ _ _ _ _ _

#print axioms jet_scale_monomial
#print axioms jet_scaled_monomial_power

end LeanProofs.IPRA.Algebra.FiniteSeries
