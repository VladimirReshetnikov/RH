import IPRADerivations.Algebra.FiniteSeries.EvaluationConstant
import IPRADerivations.Algebra.FiniteSeries.EvaluationOpposite
import IPRADerivations.Algebra.FiniteSeries.CoordinateTangent
import IPRADerivations.Algebra.FiniteSeries.CoordinateGenerator

/-! # Normalize a change of coordinate after evaluation

For a p-divisible argument with tangent p, the tangent equation
determines how the linear coefficient acts on the entire argument.
The constant term can likewise be removed after evaluation. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def coordinateError (q F N C : PTm n) := jetScale q F N (pred q) (cutBelow q F N C two)
omit [Coefficients] in
ipra_subst coordinateError [subst_jetScale,subst_cutBelow]

theorem coordinate_error_order (q F N C : PTm n) :
    Γ ⊢[PRAAx] jetVanish q F N (coordinateError q F N C) two :=
  jet_vanish_scale _ _ _ _ _ _ (cut_below_vanish _ _ _ _ _)

variable [ModularCoefficients]

theorem coordinate_normalization (q F R S p d Y T C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d)
    (low : Γ ⊢[PRAAx] jetVanish q F (succ d) Y one)
    (tan : Γ ⊢[PRAAx] entry Y one ≐ coeffScale q F p (coeffUnit q F R S))
    (zeroT : Γ ⊢[PRAAx] jetVanish q F (succ d) T one)
    (tgt : Γ ⊢[PRAAx] entry T one ≐ entry Y one)
    (div : Γ ⊢[PRAAx] jetDivisible q F p (succ d) Y)
    (eq : Γ ⊢[PRAAx] T ≐ evalJet q F R S d (succ d) Y C) :
    let E := coordinateError q F (succ d) C
    Γ ⊢[PRAAx] T ≐ evalJet q F R S d (succ d) Y (coordinateGenerator q F R S d E) := by
  have pos := le_trans Common.one_le_two hq
  have atZero := (entry_congr eq.eqSymm (.eqRefl zero)).eqTrans
    (jet_vanish_at _ _ _ _ _ _ zeroT (Common.one_le_succ d) (le_refl _))
  have linear := coordinate_linear_term _ _ _ _ _ _ _ _ _ hq hF hR hd low tan tgt div eq
  refine eq.eqTrans ((eval_jet_remove_constant _ _ _ _ _ _ _ hq hF hR low atZero).eqTrans ?_)
  refine (eval_jet_add _ _ _ _ _ _ _ _ _ pos).eqTrans (Prf.eqTrans ?_ (eval_jet_add _ _ _ _ _ _ _ _ _ pos).eqSymm)
  exact jet_add_congr _ _ _ linear (eval_jet_opposite_twice _ _ _ _ _ _ _ _ pos).eqSymm

#print axioms coordinate_error_order
#print axioms coordinate_normalization

end LeanProofs.IPRA.Algebra.FiniteSeries
