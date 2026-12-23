import IPRADerivations.Algebra.FiniteSeries.MonicTranslation
import IPRADerivations.Algebra.FiniteSeries.EvaluationHom
import IPRADerivations.Algebra.FiniteSeries.SumCancellation

/-! # Evaluating a translated quadratic extension

For the relation (Y² + δ)^D = p u it suffices to find an element B
whose translated square has the prescribed power. The lower terms
in the binomial expansion have degree below 2D, so evaluation carries
them to the corresponding terms before multiplicativity is known. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

theorem eval_translated_lower (q D r t F R S B δ : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hr : Γ ⊢[PRAAx] lt r (pw q (two*D)))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] packedEval q F R S B (two*D)
      (translatedLower q (two*D) r t (basis q (two*D) one) δ D) ≐ translatedLower q F R S B δ D := by
  have pos := le_trans Common.one_le_two hq
  have dim := doubled_degree D hD
  have hJ := le_trans Common.one_le_two dim
  refine (monic_eval_at _ _ _ _ _ _ _).eqSymm.eqTrans ?_
  refine map_additive_sum packedEvalBody rowBody rowBody _ _ _ _ D _ _
    (monic_eval_additive q F R S B (two*D) pos) ?_
  ipra_enter [hi] with [hq,pos,dim,hJ,hr,hF,hR] using
    [subst_packedEvalData,subst_rowData,subst_coeffPower,subst_coeffScalar,subst_basis,pw]
  refine (congrInst2 packedEvalBody ((row_body_at _ _ _ _ _ _ _ _).eqTrans
    (translated_cell _ _ _ _ _ _ _ _ hq hJ hr)) (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ ((row_body_at _ _ _ _ _ _ _ _).eqTrans
    (translated_cell _ _ _ _ _ _ _ _ hq hF hR)).eqSymm
  refine (monic_eval_at _ _ _ _ _ _ _).eqTrans ((monic_eval_scale _ _ _ _ _ _ _ _ pos).eqTrans ?_)
  exact scalar_right_congr _ _ _ (monic_eval_generator _ _ _ _ _ _ _ _ _ hq dim hr hF hR
    (Order.mul_lt_mul_left Common.one_le_two hi))

theorem translated_root_hom (q p D t u δ F R S B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (root : Γ ⊢[PRAAx] coeffPower q F R S (translatedSquare q F R S B δ) D ≐
      coeffScale q F p (coeffScale q F u (coeffUnit q F R S))) :
    Γ ⊢[PRAAx] coeffHom packedEvalBody q (two*D) (translatedRelation q p D u δ) t
      q F R S (packedEvalData q F R S B (two*D)) := by
  let J := two*D
  let r := translatedRelation q p D u δ
  let Y := basis q J one
  let L := translatedLower q J r t Y δ D
  let L' := translatedLower q F R S B δ D
  let A := coeffPower q J r t Y J
  have pos := le_trans Common.one_le_two hq
  have dim := doubled_degree D hD
  have hJ := le_trans Common.one_le_two dim
  have hr := translated_relation_lt q p D u δ pos
  have source : Γ ⊢[PRAAx] coeffAdd q J L A ≐
      coeffScale q J p (coeffScale q J u (coeffUnit q J r t)) :=
    (square_sum_power q J r t Y (coeffScalar q J r t δ) D hq hJ hr).eqSymm.eqTrans
      (translated_parameter_power q p D t u δ hq hD)
  have low := eval_translated_lower q D r t F R S B δ hq hD hr hF hR
  refine monic_eval_hom q J r t F R S B hq dim hr hF hR ?_
  refine coeff_add_cancel_left q F _ _ L' pos (monic_eval_reduced _ _ _ _ _ _ _ pos)
    (one_fixes_power _ _ _ _ _ _ hq hF hR) ?_
  refine (sum_congr q F low.eqSymm (.eqRefl _)).eqTrans ?_
  refine (monic_eval_add q F R S B J L A pos).eqSymm.eqTrans ?_
  refine (monic_eval_congr q F R S B J source).eqTrans ?_
  refine Prf.eqTrans ?_ (root.eqSymm.eqTrans
    (square_sum_power q F R S B (coeffScalar q F R S δ) D hq hF hR))
  refine (monic_eval_scale _ _ _ _ _ _ _ _ pos).eqTrans (scalar_right_congr _ _ _ ?_)
  exact (monic_eval_scale _ _ _ _ _ _ _ _ pos).eqTrans
    (scalar_right_congr _ _ _ (monic_eval_unit q J r t F R S B hq hJ hr hF hR))

#print axioms eval_translated_lower
#print axioms translated_root_hom

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
