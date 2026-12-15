import IPRADerivations.Algebra.FiniteSeries.CongruenceLeading
import IPRADerivations.Algebra.FiniteSeries.EvaluationLeading
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar

/-! # Tangent factor at the least row of a residue class

At row j < I all earlier coefficients in the same class vanish.
Substituting a series with tangent p thus gives the factor p^j. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem congruence_tangent (q F R S d I j p H A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (gap : Γ ⊢[PRAAx] lt j I) (live : Γ ⊢[PRAAx] lt j (succ d))
    (low : Γ ⊢[PRAAx] jetVanish q F (succ d) H one)
    (tangent : Γ ⊢[PRAAx] entry H one ≐ coeffScale q F p (coeffUnit q F R S))
    (fixed : Γ ⊢[PRAAx] jetAct q F R S (succ d) (coeffUnit q F R S) B ≐ B)
    (eq : Γ ⊢[PRAAx] congruencePart q F (succ d) I j A ≐
      evalJet q F R S d (succ d) H (congruencePart q F (succ d) I j B)) :
    Γ ⊢[PRAAx] entry A j ≐ coeffScale q F (pw p j) (entry B j) := by
  have pos := le_trans Common.one_le_two hq
  have part := congruence_support_vanish q F (succ d) I j _ gap (congruence_part_support _ _ _ _ _ B)
  have power := (coeff_power_congr q F R S tangent (.eqRefl j)).eqTrans
    (coeff_power_scaled_unit _ _ _ _ _ _ hq hF hR)
  refine (congruence_part_keep q F _ I j A j live (.eqRefl _)).eqSymm.eqTrans ?_
  refine (entry_congr eq (.eqRefl _)).eqTrans ?_
  refine (eval_jet_leading_power _ _ _ _ _ _ _ _ _ pos low part (Common.le_of_lt_succ live) live).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (congruence_part_keep _ _ _ _ _ _ _ live (.eqRefl _)) power).eqTrans ?_
  refine (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans ((coeff_scalar_left _ _ _ _ _ _ _ pos).eqTrans ?_)
  exact scalar_right_congr _ _ _ ((jet_act_at _ _ _ _ _ _ _ _ live).eqSymm.eqTrans
    (entry_congr fixed (.eqRefl _)))

#print axioms congruence_tangent

end LeanProofs.IPRA.Algebra.FiniteSeries
