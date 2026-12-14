import IPRADerivations.Algebra.FiniteSeries.ActionAdd
import IPRADerivations.Algebra.FiniteSeries.DegreeClassActions
import IPRADerivations.Algebra.FiniteSeries.FrobeniusGram
import IPRADerivations.Algebra.FiniteSeries.HomogeneousPower
import IPRADerivations.Algebra.FiniteSeries.TaylorEvaluation
import IPRADerivations.Algebra.FiniteSeries.ZeroSeries

/-! # Comparing two weighted evaluations at a linear form

After a change of variable B ↦ X·B, the i-th Taylor coefficient gains
the factor X^i. Since each summand remains homogeneous of degree i,
the degree weights can be compared directly on the coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem degree_weights_congr (w : PTm 2) (q F d L r : PTm n) {A B : PTm n}
    (eq : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] degreeWeights w q F d L A r ≐ degreeWeights w q F d L B r := by
  ipra_rw [eq] using [subst_degreeWeights]

theorem linear_power_act_weights (w : PTm 2) (q F R S d L B C i r : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hB : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) B)
    (hom : Γ ⊢[PRAAx] wordHomogeneous q F d L one B) :
    let N := wordLength d L
    let P := jetPower q F R S N B i
    Γ ⊢[PRAAx] degreeWeights w q F d L (jetAct q F R S N C P) r ≐
      jetAct q F R S N (coeffScale q F (inst2 w i r) C) P := by
  dsimp only
  have line := word_homogeneous_linear_power q F R S d L B i hB hom
  exact (homogeneous_weights w _ _ _ _ _ _ r (word_homogeneous_act _ _ _ _ _ _ _ C _ line)).eqTrans
    (jet_act_scaled_coeff _ _ _ _ _ _ _ _ hq).eqSymm

private theorem taylor_weight_pair (w v : PTm 2) (q F R S d L B C X i U V r s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hB : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) B)
    (hom : Γ ⊢[PRAAx] wordHomogeneous q F d L one B)
    (row : Γ ⊢[PRAAx] coeffScale q F (inst2 w i r) (coeffMul q F R S C U) ≐
      coeffScale q F (inst2 v i s) (coeffMul q F R S V (coeffPower q F R S X i))) :
    let N := wordLength d L
    let Z := jetAct q F R S N X B
    Γ ⊢[PRAAx] degreeWeights w q F d L
        (jetAct q F R S N C (jetAct q F R S N U (jetPower q F R S N B i))) r ≐
      degreeWeights v q F d L (jetAct q F R S N V (jetPower q F R S N Z i)) s := by
  dsimp only
  have pos := le_trans Common.one_le_two hq
  refine (degree_weights_congr _ _ _ _ _ _ (jet_act_pair _ _ _ _ _ _ _ _ hq hF hR)).eqTrans ?_
  refine Prf.eqTrans ?_ (degree_weights_congr _ _ _ _ _ _
    ((jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_act_power _ _ _ _ _ _ _ _ hq hF hR)).eqTrans
      (jet_act_pair _ _ _ _ _ _ _ _ hq hF hR))).eqSymm
  refine (linear_power_act_weights _ _ _ _ _ _ _ _ _ _ _ pos hB hom).eqTrans ?_
  exact (jet_act_congr _ _ _ _ _ row (.eqRefl _)).eqTrans
    (linear_power_act_weights _ _ _ _ _ _ _ _ _ _ _ pos hB hom).eqSymm

theorem taylor_weights (w v f g : PTm 2) (q F R S d L t B C X x y r s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hB : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) B)
    (hom : Γ ⊢[PRAAx] wordHomogeneous q F d L one B)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      coeffScale (Syn.shift q) (Syn.shift F) (inst2 w (var 0) (Syn.shift r))
        (coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
          (Syn.shift C) (inst2 f (var 0) (Syn.shift x))) ≐
      coeffScale (Syn.shift q) (Syn.shift F) (inst2 v (var 0) (Syn.shift s))
        (coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
          (inst2 g (var 0) (Syn.shift y))
          (coeffPower (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift X) (var 0))))) :
    let N := wordLength d L
    let Z := jetAct q F R S N X B
    Γ ⊢[PRAAx] degreeWeights w q F d L (jetAct q F R S N C (taylorAt f q F R S N t B x)) r ≐
      degreeWeights v q F d L (taylorAt g q F R S N t Z y) s := by
  dsimp only
  have pos := le_trans Common.one_le_two hq
  ipra_induct_upto t using [subst_degreeWeights,subst_jetAct,subst_wordLength,subst_taylorAt]
  · refine (degree_weights_congr _ _ _ _ _ _
      ((jet_act_congr _ _ _ _ _ (.eqRefl _) (taylor_at_zero f _ _ _ _ _ _ _)).eqTrans
        (jet_act_zero_series _ _ _ _ _ _ pos))).eqTrans ?_
    refine (degree_weights_zero w _ _ _ _ _).eqTrans ?_
    exact ((degree_weights_congr _ _ _ _ _ _ (taylor_at_zero g _ _ _ _ _ _ _)).eqTrans
      (degree_weights_zero v _ _ _ _ _)).eqSymm
  · ipra_step [ih,hi] with [hq,hF,hR,hB,hom,pos] using [subst_degreeWeights,subst_jetAct,
      subst_wordLength,subst_taylorAt,subst_jetSupport,subst_wordHomogeneous,pw]
    refine (degree_weights_congr _ _ _ _ _ _
      ((jet_act_congr _ _ _ _ _ (.eqRefl _) (taylor_at_succ f _ _ _ _ _ _ _ _)).eqTrans
        (jet_act_add _ _ _ _ _ _ _ _ pos))).eqTrans ?_
    refine (degree_weights_add w _ _ _ _ _ _ _ pos).eqTrans ?_
    refine Prf.eqTrans ?_ ((degree_weights_congr _ _ _ _ _ _ (taylor_at_succ g _ _ _ _ _ _ _ _)).eqTrans
      (degree_weights_add v _ _ _ _ _ _ _ pos)).eqSymm
    refine jet_add_congr _ _ _ ih ?_
    exact taylor_weight_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR hB hom (rows.allOpen.wk2.impE hi)

#print axioms degree_weights_congr
#print axioms linear_power_act_weights
#print axioms taylor_weights

end LeanProofs.IPRA.Algebra.FiniteSeries
