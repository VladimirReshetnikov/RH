import IPRADerivations.Algebra.FiniteSeries.CharacterOrthogonality
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers
import IPRADerivations.Algebra.FiniteSeries.JetRescale
import IPRADerivations.Algebra.FiniteSeries.MonomialUnit

/-! # Read the coefficient of the second logarithmic derivative

The two factors Xz first combine to a monomial with coefficient
X². Its unit factor is part of the definition of the coefficient
power, so the input series need not be normalized. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def logSecondTarget (q F R S N p X G : PTm n) :=
  let z := indeterminateJet q F R S N
  let act := jetAct q F R S N X
  let mul := jetMul q F R S N
  jetScale q F N (pred q) (jetScale q F N (pw p (succ two)) (act (act (mul z (mul z G)))))
omit [Coefficients] in
ipra_subst logSecondTarget [pw,subst_jetScale,subst_jetAct,subst_jetMul,subst_indeterminateJet]

theorem jet_rescale_shift_at (q F R S N X A i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hi : Γ ⊢[PRAAx] le i j) (hj : Γ ⊢[PRAAx] lt j N) :
    let pow := coeffPower q F R S X
    Γ ⊢[PRAAx] entry (jetMul q F R S N (jetMonomial q F N i (pow i))
      (jetRescale q F R S N X A)) j ≐ coeffMul q F R S (pow j) (entry A (monus j i)) := by
  have hm := lt_of_le_of_lt (Common.monus_le_self j i) hj
  refine (jet_monomial_mul_at _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hj hi).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_rescale_at _ _ _ _ _ _ _ _ hm)).eqTrans ?_
  refine (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  refine mul_pair_congr _ _ _ _ ?_ (.eqRefl _)
  exact (coeff_power_add _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans
    (coeff_power_congr _ _ _ _ (.eqRefl _) (eq_add_of_le hi).eqSymm)

theorem jet_double_act_shift (q F R S N X G : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let z := indeterminateJet q F R S N
    let act := jetAct q F R S N X
    let mul := jetMul q F R S N
    Γ ⊢[PRAAx] act (act (mul z (mul z G))) ≐
      mul (jetMonomial q F N two (coeffPower q F R S X two)) G := by
  have pos := le_trans Common.one_le_two hq
  refine (jet_act_pair _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqSymm).eqTrans ?_
  refine (jet_act_mul _ _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  refine jet_mul_congr _ _ _ _ _ ?_ (.eqRefl _)
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_monomial_mul _ _ _ _ _ _ _ _ _ pos)).eqTrans ?_
  refine (jet_act_monomial _ _ _ _ _ _ _ _ pos).eqTrans ?_
  refine jet_monomial_congr _ _ _ (by ipra_ring) ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (unit_square _ _ _ _ hq hF hR)).eqTrans ?_
  exact (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans (coeff_power_square _ _ _ _ _ hq hF hR).eqSymm

theorem log_second_target_at (q F R S N p X A j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hj : Γ ⊢[PRAAx] le two j) (hn : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (logSecondTarget q F R S N p X (jetRescale q F R S N X A)) j ≐
      coeffScale q F (pred q) (coeffScale q F (pw p (succ two))
        (coeffMul q F R S (coeffPower q F R S X j) (entry A (monus j two)))) := by
  refine (jet_scale_at _ _ _ _ _ _ hn).eqTrans (scalar_right_congr _ _ _ ?_)
  refine (jet_scale_at _ _ _ _ _ _ hn).eqTrans (scalar_right_congr _ _ _ ?_)
  exact (entry_congr (jet_double_act_shift _ _ _ _ _ _ _ hq hF hR) (.eqRefl _)).eqTrans
    (jet_rescale_shift_at _ _ _ _ _ _ _ _ _ hq hF hR hj hn)

#print axioms jet_rescale_shift_at
#print axioms jet_double_act_shift
#print axioms log_second_target_at

end LeanProofs.IPRA.Algebra.FiniteSeries
