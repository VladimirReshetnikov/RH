import IPRADerivations.Algebra.FiniteSeries.CongruenceZeroLeading
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers

/-! # Change of variable at the first positive row of class zero

For an argument with tangent p, the row of degree I acquires the
factor p^I. Only the selected class-zero pieces need to agree. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem congruence_zero_tangent (q F R S d I p H A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hI : Γ ⊢[PRAAx] le one I) (live : Γ ⊢[PRAAx] lt I (succ d))
    (low : Γ ⊢[PRAAx] jetVanish q F (succ d) H one)
    (tangent : Γ ⊢[PRAAx] entry H one ≐ coeffScale q F p (coeffUnit q F R S))
    (fixed : Γ ⊢[PRAAx] jetAct q F R S (succ d) (coeffUnit q F R S) B ≐ B)
    (eq : Γ ⊢[PRAAx] congruencePart q F (succ d) I zero A ≐
      evalJet q F R S d (succ d) H (congruencePart q F (succ d) I zero B)) :
    Γ ⊢[PRAAx] entry A I ≐ coeffScale q F (pw p I) (entry B I) := by
  have pos := le_trans Common.one_le_two hq
  have hit := period_rem_zero I hI
  have power := (coeff_power_congr q F R S tangent (.eqRefl I)).eqTrans
    (coeff_power_scaled_unit _ _ _ _ _ _ hq hF hR)
  refine (congruence_part_keep q F _ _ _ _ _ live hit).eqSymm.eqTrans ?_
  refine (entry_congr eq (.eqRefl _)).eqTrans ?_
  refine (eval_jet_class_zero_leading _ _ _ _ _ _ _ _ _ pos low
    (congruence_part_support _ _ _ _ _ _) hI (Common.le_of_lt_succ live) live).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (congruence_part_keep _ _ _ _ _ _ _ live hit) power).eqTrans ?_
  refine (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans ((coeff_scalar_left _ _ _ _ _ _ _ pos).eqTrans ?_)
  exact scalar_right_congr _ _ _ ((jet_act_at _ _ _ _ _ _ _ _ live).eqSymm.eqTrans
    (entry_congr fixed (.eqRefl _)))

#print axioms congruence_zero_tangent

end LeanProofs.IPRA.Algebra.FiniteSeries
