import IPRADerivations.Algebra.FiniteSeries.EvaluationAction
import IPRADerivations.Algebra.FiniteSeries.MapPowerAction

/-! # Multiplication under evaluation of a monic packet

The defining relation is needed only for the last basis vector:
multiplying it by the generator raises its degree to F. After this
boundary case the identity extends to all powers and all inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}


omit [CoordinateCoefficients] in
private theorem generator_step (q F R S J r s X i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (root : Γ ⊢[PRAAx] packedEval q J r s X F (coeffPower q F R S (basis q F one) F) ≐ coeffPower q J r s X F)
    (hi : Γ ⊢[PRAAx] lt i F) :
    Γ ⊢[PRAAx] packedEval q J r s X F
      (coeffMul q F R S (basis q F one) (basis q F i)) ≐
      coeffMul q J r s X (coeffPower q J r s X i) := by
  have pos := le_trans Common.one_le_two hq
  have d := le_trans Common.one_le_two hF
  have step := (coeff_power_succ q F R S (basis q F one) i).eqTrans
    ((mul_pair_congr _ _ _ _ (generator_power _ _ _ _ _ hq hF hR hi) (.eqRefl _)).eqTrans
      (Coefficients.coeff_mul_comm _ _ _ _ _ _ pos d))
  refine (monic_eval_congr _ _ _ _ _ _ step.eqSymm).eqTrans ?_
  refine Prf.eqTrans ?_ ((coeff_power_succ q J r s X i).eqTrans (Coefficients.coeff_mul_comm _ _ _ _ _ _ pos hJ))
  ipra_cases (lt_or_eq_of_le hi) as [lo,top] with [hq,hF,hR,hJ,hr,root]
  · exact monic_eval_generator _ _ _ _ _ _ _ _ _ hq hF hR hJ hr lo
  · ipra_rw [top] using [subst_packedEval,subst_coeffPower]
    exact root

theorem monic_eval_mul_generator (q F R S J r s X A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (root : Γ ⊢[PRAAx] packedEval q J r s X F (coeffPower q F R S (basis q F one) F) ≐ coeffPower q J r s X F) :
    Γ ⊢[PRAAx] packedEval q J r s X F (coeffMul q F R S (basis q F one) A) ≐
      coeffMul q J r s X (packedEval q J r s X F A) := by
  refine monic_eval_action _ _ _ _ _ _ _ _ _ _ _ hq (le_trans Common.one_le_two hF) hJ ?_
  ipra_enter [hi] with [hq,hF,hR,hJ,hr,root] using
    [subst_packedEval,subst_coeffPower,subst_basis,pw]
  exact generator_step _ _ _ _ _ _ _ _ _ hq hF hR hJ hr root hi

theorem monic_eval_mul_power (q F R S J r s X A i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (root : Γ ⊢[PRAAx] packedEval q J r s X F (coeffPower q F R S (basis q F one) F) ≐ coeffPower q J r s X F) :
    Γ ⊢[PRAAx] packedEval q J r s X F (coeffMul q F R S (coeffPower q F R S (basis q F one) i) A) ≐
      coeffMul q J r s (coeffPower q J r s X i) (packedEval q J r s X F A) := by
  have d := le_trans Common.one_le_two hF
  refine (monic_eval_at _ _ _ _ _ _ _).eqSymm.eqTrans ?_
  refine Prf.eqTrans (map_power_action packedEvalBody q F R S J r s (packedEvalData q J r s X F)
    (basis q F one) X A i hq d hR hJ hr ?_ ?_)
    (mul_pair_congr _ _ _ _ (.eqRefl _) (monic_eval_at _ _ _ _ _ _ _))
  · refine (monic_eval_at _ _ _ _ _ _ _).eqTrans ?_
    refine (monic_eval_congr _ _ _ _ _ _ (monic_unit_action _ _ _ _ _ hq d hR)).eqTrans ?_
    refine (monic_eval_scale _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans ?_
    exact (scalar_right_congr _ _ _ (monic_eval_at _ _ _ _ _ _ _).eqSymm).eqTrans
      (monic_unit_action _ _ _ _ _ hq hJ hr).eqSymm
  · unfold coeffActionMap
    ipra_enter [] with [hq,hF,hR,hJ,hr,root] using
      [subst_packedEval,subst_coeffPower,subst_packedEvalData,subst_basis,pw]
    refine (monic_eval_at _ _ _ _ _ _ _).eqTrans ?_
    exact (monic_eval_mul_generator _ _ _ _ _ _ _ _ _ hq hF hR hJ hr root).eqTrans
      (mul_pair_congr _ _ _ _ (.eqRefl _) (monic_eval_at _ _ _ _ _ _ _).eqSymm)

theorem monic_eval_mul (q F R S J r s X A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (root : Γ ⊢[PRAAx] packedEval q J r s X F (coeffPower q F R S (basis q F one) F) ≐ coeffPower q J r s X F) :
    Γ ⊢[PRAAx] packedEval q J r s X F (coeffMul q F R S A B) ≐
      coeffMul q J r s (packedEval q J r s X F A) (packedEval q J r s X F B) := by
  have d := le_trans Common.one_le_two hF
  refine monic_eval_action _ _ _ _ _ _ _ _ _ _ _ hq d hJ ?_
  ipra_enter [hi] with [hq,hF,hR,hJ,hr,root,d] using
    [subst_packedEval,subst_coeffPower,subst_basis,pw]
  have pos := le_trans Common.one_le_two hq
  refine (monic_eval_congr _ _ _ _ _ _ (Coefficients.coeff_mul_comm _ _ _ _ _ _ pos d)).eqTrans ?_
  refine (monic_eval_congr _ _ _ _ _ _ (mul_pair_congr _ _ _ _
    (generator_power _ _ _ (Syn.shift S) _ hq hF hR hi).eqSymm (.eqRefl _))).eqTrans ?_
  exact (monic_eval_mul_power _ _ _ _ _ _ _ _ _ _ hq hF hR hJ hr root).eqTrans
    (Coefficients.coeff_mul_comm _ _ _ _ _ _ pos hJ)

#print axioms monic_eval_mul_generator
#print axioms monic_eval_mul_power
#print axioms monic_eval_mul

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
