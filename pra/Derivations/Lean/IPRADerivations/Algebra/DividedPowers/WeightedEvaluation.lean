import IPRADerivations.Algebra.DividedPowers.WeightedPower
import IPRADerivations.Algebra.DividedPowers.WeightHom

/-! # Polynomial evaluation commutes with weighting

Apply the weights to the argument Z. The coefficients of the
polynomial A are scalars, so no weights act on their indices. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem weights_table_taylor (w : PTm 2) (q F R S N t m Z A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hw : Γ ⊢[PRAAx] inst2 w zero t ≐ one)
    (hm : Γ ⊢[PRAAx] weightsMultiplicative w q F R S N t) :
    Γ ⊢[PRAAx] jetWeights w q F N t (tableTaylor q F R S N m Z A) ≐
      taylorAt jetEntry q F R S N m (jetWeights w q F N t Z) A := by
  ipra_induct m using [subst_jetWeights,subst_tableTaylor,subst_taylorAt]
  · refine (jet_weights_congr w _ _ _ _ (table_taylor_zero _ _ _ _ _ _ _)).eqTrans ?_
    exact (jet_weights_zero w _ _ _ _).eqTrans (taylor_at_zero _ _ _ _ _ _ _ _).eqSymm
  · ipra_step [ih] with [hq,hF,hR,hw,hm] using [subst_weightsMultiplicative,subst_jetWeights,
      subst_tableTaylor,subst_taylorAt,subst_inst2,pw]
    have pos := le_trans Common.one_le_two hq
    refine (jet_weights_congr w _ _ _ _ (table_taylor_succ _ _ _ _ _ _ _ _)).eqTrans
      (Prf.eqTrans ?_ (taylor_at_succ _ _ _ _ _ _ _ _ _).eqSymm)
    refine (jet_weights_add w _ _ _ _ _ _ pos).eqTrans (jet_add_congr _ _ _ ih ?_)
    exact (jet_weights_act w _ _ _ _ _ _ _ _ pos hF).eqTrans
      (jet_act_congr _ _ _ _ _ (jet_entry _ _).eqSymm
        (weights_table_power w _ _ _ _ _ _ _ _ hq hF hR hw hm))

theorem weights_eval_table (w : PTm 2) (q F R S d N t Z A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hw : Γ ⊢[PRAAx] inst2 w zero t ≐ one)
    (hm : Γ ⊢[PRAAx] weightsMultiplicative w q F R S N t) :
    Γ ⊢[PRAAx] jetWeights w q F N t (evalTable q F R S d N Z A) ≐
      evalJet q F R S d N (jetWeights w q F N t Z) A :=
  weights_table_taylor w q F R S N t (succ d) Z A hq hF hR hw hm

namespace OrdinaryRing

open TableRing

variable (c : TableContext Γ) (w : PTm 2) (t d : PTm n)

theorem weight_map_eval (Z A : PTm n) (hw : Γ ⊢[PRAAx] inst2 w zero t ≐ one)
    (hm : Γ ⊢[PRAAx] weightsMultiplicative w c.q c.F c.R c.S c.N t) :
    weightMap c w t (ofTable c (evalTable c.q c.F c.R c.S d c.N Z A)) =
      ofJet c (evalJet c.q c.F c.R c.S d c.N (jetWeights w c.q c.F c.N t Z) A) :=
  of_jet_congr c (weights_eval_table w _ _ _ _ _ _ _ _ _ c.hq c.hF c.hR hw hm)

theorem weight_map_eval_rescale (z Z A : PTm n) (hw : Γ ⊢[PRAAx] inst2 w zero t ≐ one)
    (hm : Γ ⊢[PRAAx] weightsMultiplicative w c.q c.F c.R c.S c.N t) :
    let D := jetRescale c.q c.F c.R c.S c.N z
    weightMap c w t (ofTable c (evalTable c.q c.F c.R c.S d c.N (D Z) A)) =
      ofJet c (evalJet c.q c.F c.R c.S d c.N (D (jetWeights w c.q c.F c.N t Z)) A) := by
  intro D
  exact (weight_map_eval c w t d (D Z) A hw hm).trans (of_jet_congr c (eval_jet_congr _ _ _ _ _ _
    (jet_weights_rescale w _ _ _ _ _ _ _ _ (table_modulus_pos c) c.hF) (.eqRefl _)))

#print axioms weight_map_eval
#print axioms weight_map_eval_rescale

end OrdinaryRing

#print axioms weights_table_taylor
#print axioms weights_eval_table

end LeanProofs.IPRA.Algebra.DividedPowers
