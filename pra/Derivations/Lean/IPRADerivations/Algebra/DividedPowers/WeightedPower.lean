import IPRADerivations.Algebra.DividedPowers.TableEvaluation
import IPRADerivations.Algebra.FiniteSeries.JetWeights

/-! # Multiplicative weights take table powers to ordinary jet powers

The multiplication law has two universally quantified arguments,
so it can be used at the fresh exponent of the induction step. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def weightProduct (w : PTm 2) (q F R S N t X Y : PTm n) :=
  let W := jetWeights w q F N t
  W (tableMul q F R S N X Y) ≐ jetMul q F R S N (W X) (W Y)
omit [Coefficients] in
ipra_subst weightProduct [subst_jetWeights,subst_tableMul,subst_jetMul]

def weightsMultiplicative (w : PTm 2) (q F R S N t : PTm n) :=
  Fm.all (Fm.all (weightProduct w (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift F))
    (Syn.shift (Syn.shift R)) (Syn.shift (Syn.shift S)) (Syn.shift (Syn.shift N))
    (Syn.shift (Syn.shift t)) (var 1) (var 0)))
omit [Coefficients] in
ipra_subst weightsMultiplicative [subst_weightProduct,Syn.subst_shift,Syn.shift_subst]

theorem weights_mul {w : PTm 2} {q F R S N t : PTm n}
    (hm : Γ ⊢[PRAAx] weightsMultiplicative w q F R S N t) (X Y : PTm n) :
    let W := jetWeights w q F N t
    Γ ⊢[PRAAx] W (tableMul q F R S N X Y) ≐ jetMul q F R S N (W X) (W Y) := by
  change Γ ⊢[PRAAx] weightProduct w q F R S N t X Y
  unfold weightsMultiplicative at hm
  ipra_elims hm at [X,Y] using [subst_weightProduct]

theorem weights_table_power (w : PTm 2) (q F R S N t Z i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hw : Γ ⊢[PRAAx] inst2 w zero t ≐ one)
    (hm : Γ ⊢[PRAAx] weightsMultiplicative w q F R S N t) :
    Γ ⊢[PRAAx] jetWeights w q F N t (tablePower q F R S N Z i) ≐
      jetPower q F R S N (jetWeights w q F N t Z) i := by
  ipra_induct i using [subst_jetWeights,subst_tablePower,subst_jetPower]
  · refine (jet_weights_congr w _ _ _ _ (table_power_zero _ _ _ _ _ _)).eqTrans ?_
    exact (jet_weights_const w _ _ _ _ _ hw).eqTrans
      ((jet_unit_one _ _ _ _ _ hq hF hR).eqTrans (jet_power_zero _ _ _ _ _ _).eqSymm)
  · ipra_step [ih] with [hm] using
      [subst_weightsMultiplicative,subst_jetWeights,subst_tablePower,subst_jetPower]
    refine (jet_weights_congr w _ _ _ _ (table_power_succ _ _ _ _ _ _ _)).eqTrans ?_
    exact (weights_mul hm _ _).eqTrans ((jet_mul_congr _ _ _ _ _ ih (.eqRefl _)).eqTrans
      (jet_power_succ _ _ _ _ _ _ _).eqSymm)

#print axioms weights_mul
#print axioms weights_table_power

end LeanProofs.IPRA.Algebra.DividedPowers
