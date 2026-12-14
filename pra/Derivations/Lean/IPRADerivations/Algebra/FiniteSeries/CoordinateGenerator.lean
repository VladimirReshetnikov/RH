import IPRADerivations.Algebra.FiniteSeries.EvaluationLinear
import IPRADerivations.Algebra.FiniteSeries.EvaluationLinearTerm
import IPRADerivations.Algebra.FiniteSeries.ModularScale

/-! # Inverse equation for a change of coordinate

The generator is the indeterminate minus E. Evaluating it at Y gives
a coordinate T. Adding E(Y) recovers Y whenever the unit fixes Y.
Scaling E by one keeps the statement valid for unreduced input codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def coordinateGenerator (q F R S d E : PTm n) :=
  jetAdd q F (succ d) (jetMonomial q F (succ d) one (coeffUnit q F R S))
    (jetScale q F (succ d) (pred q) E)
omit [Coefficients] in
ipra_subst coordinateGenerator [subst_jetAdd,subst_jetMonomial,subst_coeffUnit,subst_jetScale]

variable [ModularCoefficients]

theorem coordinate_generator_inverse (q F R S d T Y E : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d)
    (fix : Γ ⊢[PRAAx] jetAct q F R S (succ d) (coeffUnit q F R S) Y ≐ Y)
    (change : Γ ⊢[PRAAx] T ≐ evalJet q F R S d (succ d) Y (coordinateGenerator q F R S d E)) :
    Γ ⊢[PRAAx] Y ≐ jetAdd q F (succ d) T
      (evalJet q F R S d (succ d) Y (jetScale q F (succ d) one E)) := by
  have pos := le_trans Common.one_le_two hq
  have total : Γ ⊢[PRAAx] pred q + one ≐ q :=
    (succ_eq_add_one _).eqSymm.eqTrans (Common.pos_of_one_le pos).eqSymm
  have linear := eval_jet_linear_term q F R S d (succ d) Y _ hq hF hR hd
    (unit_square _ _ _ _ hq hF hR)
  unfold coordinateGenerator at change
  refine .eqSymm ?_
  refine (jet_add_congr _ _ _ (change.eqTrans (eval_jet_add _ _ _ _ _ _ _ _ _ pos))
    (eval_jet_scale _ _ _ _ _ _ _ _ _ pos)).eqTrans ?_
  refine (jet_add_assoc _ _ _ _ _ _ pos).eqTrans ?_
  refine (jet_add_congr _ _ _ linear ?_).eqTrans
    ((jet_add_comm _ _ _ _ _).eqTrans ((jet_zero_add_act _ _ _ _ _ _ _ pos).eqTrans fix))
  refine (jet_add_congr _ _ _ (eval_jet_scale _ _ _ _ _ _ _ _ _ pos) (.eqRefl _)).eqTrans ?_
  refine (jet_scale_add _ _ _ _ _ _ pos).eqSymm.eqTrans ?_
  exact (jet_scale_congr _ _ _ total (.eqRefl _)).eqTrans (jet_scale_modulus _ _ _ _ pos)

#print axioms subst_coordinateGenerator
#print axioms coordinate_generator_inverse

end LeanProofs.IPRA.Algebra.FiniteSeries
