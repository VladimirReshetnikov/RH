import IPRADerivations.Algebra.FiniteSeries.EvaluationProduct
import IPRADerivations.Algebra.FiniteSeries.EvaluationDilation
import IPRADerivations.Algebra.FiniteSeries.EvaluationRescale
import IPRADerivations.Algebra.FiniteSeries.LinearOrder
import IPRADerivations.Algebra.FiniteSeries.SlopeMatch

/-! # One integral twist suffices for all supported linear forms

The univariate equation only involves d+1 entries. After evaluation
the same witness works on every row, with support supplied by the
form itself. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def jetTwist (q F R S N z t Y : PTm n) :=
  jetPower q F R S N (jetRescale q F R S N z Y) t
omit [Coefficients] in
ipra_subst jetTwist [subst_jetPower,subst_jetRescale]

def univariateTwist (p k F R S d e z g W Y : PTm n) :=
  let q := pw p k
  let N := succ d
  primitiveResidue p k F R S z (pred (pw p e)) ⋏
    (Y ≐ jetMul q F R S N (jetTwist q F R S N z (twistExponent p k d g) Y)
      (jetDilation q F N p W))
omit [Coefficients] in
ipra_subst univariateTwist [pw,subst_primitiveResidue,subst_jetMul,subst_jetTwist,
  subst_twistExponent,subst_jetDilation]

theorem eval_jet_twist (q F R S d L z t Z Y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) Z)
    (hom : Γ ⊢[PRAAx] wordHomogeneous q F d L one Z) :
    let E := evalJet q F R S d (wordLength d L) Z
    Γ ⊢[PRAAx] E (jetTwist q F R S (succ d) z t Y) ≐ wordTwist q F R S d L z t (E Y) := by
  have low := word_linear_vanish _ _ _ _ _ hom
  refine (eval_jet_power _ _ _ _ _ _ _ _ _ _ hq hF hR low (le_refl _)).eqTrans ?_
  exact jet_power_congr _ _ _ _ _ (word_rescale_eval _ _ _ _ _ _ _ _ _ hq hF hR supp hom).eqSymm
    (.eqRefl _)

theorem twist_relation_of_univariate (p k F R S d L e z g W Y Z : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) Z)
    (hom : Γ ⊢[PRAAx] wordHomogeneous (pw p k) F d L one Z)
    (rel : Γ ⊢[PRAAx] univariateTwist p k F R S d e z g W Y) :
    let E := evalJet (pw p k) F R S d (wordLength d L) Z
    Γ ⊢[PRAAx] twistRelation p k F R S d L e z g (E W) (E Y) := by
  have low := word_linear_vanish _ _ _ _ _ hom
  refine .andI rel.andE₁ (.andI ?_ ?_)
  · exact taylor_at_support _ _ _ _ _ _ _ _ _ _ _ (word_mask_zero _ _) (word_support_closed _ _) supp
  refine (eval_jet_congr _ _ _ _ _ _ (.eqRefl _) rel.andE₂).eqTrans ?_
  refine (eval_jet_mul _ _ _ _ _ _ _ _ _ _ hq hF hR low (le_refl _)).eqTrans ?_
  exact jet_mul_congr _ _ _ _ _ (eval_jet_twist _ _ _ _ _ _ _ _ _ _ hq hF hR supp hom)
    (word_dilation_eval _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) supp hom).eqSymm

#print axioms eval_jet_twist
#print axioms twist_relation_of_univariate

end LeanProofs.IPRA.Algebra.FiniteSeries
