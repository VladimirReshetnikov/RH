import IPRADerivations.Algebra.FiniteSeries.EvaluationTangent
import IPRADerivations.Algebra.FiniteSeries.EvaluationLinearTerm

/-! # Linear term of a change of coordinate

If T = C(Y) and T and Y have the same tangent p times the unit,
the linear term of C acts as the identity on a p-divisible Y.
Comparing tangents avoids cancelling p in the coefficient ring. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem coordinate_linear_term (q F R S p d Y T C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d)
    (low : Γ ⊢[PRAAx] jetVanish q F (succ d) Y one)
    (tan : Γ ⊢[PRAAx] entry Y one ≐ coeffScale q F p (coeffUnit q F R S))
    (tgt : Γ ⊢[PRAAx] entry T one ≐ entry Y one)
    (div : Γ ⊢[PRAAx] jetDivisible q F p (succ d) Y)
    (eq : Γ ⊢[PRAAx] T ≐ evalJet q F R S d (succ d) Y C) :
    Γ ⊢[PRAAx] evalJet q F R S d (succ d) Y (jetMonomial q F (succ d) one (entry C one)) ≐
      evalJet q F R S d (succ d) Y (jetMonomial q F (succ d) one (coeffUnit q F R S)) := by
  have pos := le_trans Common.one_le_two hq
  have fix : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) (entry Y one) ≐ entry Y one := by
    refine (mul_pair_congr _ _ _ _ (.eqRefl _) tan).eqTrans ?_
    exact (coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqTrans
      ((scalar_right_congr _ _ _ (unit_square _ _ _ _ hq hF hR)).eqTrans tan.eqSymm)
  refine eval_jet_linear_term_congr _ _ _ _ _ _ _ _ _ _ hq hF hR hd div ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) tan.eqSymm).eqTrans ?_
  refine (eval_jet_tangent _ _ _ _ _ _ _ _ pos hd (Common.lt_succ_of_le hd) low fix).eqSymm.eqTrans ?_
  refine (entry_congr eq.eqSymm (.eqRefl _)).eqTrans ?_
  exact tgt.eqTrans (fix.eqSymm.eqTrans (mul_pair_congr _ _ _ _ (.eqRefl _) tan))

#print axioms coordinate_linear_term

end LeanProofs.IPRA.Algebra.FiniteSeries
