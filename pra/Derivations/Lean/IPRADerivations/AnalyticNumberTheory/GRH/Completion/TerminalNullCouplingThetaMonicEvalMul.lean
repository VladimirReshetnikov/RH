import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMonicEvalAction
import IPRADerivations.Algebra.FiniteSeries.MapPowerAction

/-! # Multiplication under evaluation of a monic packet

The defining relation is needed only for the last basis vector:
multiplying it by the generator raises its degree to F. After this
boundary case the identity extends to all powers and all inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold)
open TerminalRowMultiplicity (digitRows subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem generator_step (q F R S J r s X i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (root : Γ ⊢[PRAAx] monicEval q J r s X F (generatorPower q F R S F) ≐ monicPower q J r s X F)
    (hi : Γ ⊢[PRAAx] lt i F) :
    Γ ⊢[PRAAx] monicEval q J r s X F
      (monicMul q F R S (MonicBasis.basis q F one) (MonicBasis.basis q F i)) ≐
      monicMul q J r s X (monicPower q J r s X i) := by
  have pos := le_trans Common.one_le_two hq
  have d := le_trans Common.one_le_two hF
  have step := (monic_power_succ q F R S (MonicBasis.basis q F one) i).eqTrans
    ((mul_pair_congr _ _ _ _ (MonicBasis.generator_power _ _ _ _ _ hq hF hR hi) (.eqRefl _)).eqTrans
      (Coefficients.coeff_mul_comm _ _ _ _ _ _ pos d))
  refine (monic_eval_congr _ _ _ _ _ _ step.eqSymm).eqTrans ?_
  refine Prf.eqTrans ?_ ((monic_power_succ q J r s X i).eqTrans (Coefficients.coeff_mul_comm _ _ _ _ _ _ pos hJ))
  ipra_cases (lt_or_eq_of_le hi) as [lo,top] with [hq,hF,hR,hJ,hr,root]
  · exact monic_eval_generator _ _ _ _ _ _ _ _ _ hq hF hR hJ hr lo
  · ipra_rw [top] using [subst_monicEval,subst_monicPower]
    exact root

theorem monic_eval_mul_generator (q F R S J r s X A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (root : Γ ⊢[PRAAx] monicEval q J r s X F (generatorPower q F R S F) ≐ monicPower q J r s X F) :
    Γ ⊢[PRAAx] monicEval q J r s X F (monicMul q F R S (MonicBasis.basis q F one) A) ≐
      monicMul q J r s X (monicEval q J r s X F A) := by
  refine monic_eval_action _ _ _ _ _ _ _ _ _ _ _ hq (le_trans Common.one_le_two hF) hJ ?_
  ipra_enter [hi] with [hq,hF,hR,hJ,hr,root] using
    [subst_monicEval,subst_monicPower,subst_generatorPower,MonicBasis.subst_basis,pw]
  exact generator_step _ _ _ _ _ _ _ _ _ hq hF hR hJ hr root hi

theorem monic_eval_mul_power (q F R S J r s X A i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (root : Γ ⊢[PRAAx] monicEval q J r s X F (generatorPower q F R S F) ≐ monicPower q J r s X F) :
    Γ ⊢[PRAAx] monicEval q J r s X F (monicMul q F R S (generatorPower q F R S i) A) ≐
      monicMul q J r s (monicPower q J r s X i) (monicEval q J r s X F A) := by
  have d := le_trans Common.one_le_two hF
  refine (monic_eval_at _ _ _ _ _ _ _).eqSymm.eqTrans ?_
  refine Prf.eqTrans (map_power_action monicEvalBody q F R S J r s (monicEvalData q J r s X F)
    (MonicBasis.basis q F one) X A i hq d hR hJ hr ?_ ?_)
    (mul_pair_congr _ _ _ _ (.eqRefl _) (monic_eval_at _ _ _ _ _ _ _))
  · refine (monic_eval_at _ _ _ _ _ _ _).eqTrans ?_
    refine (monic_eval_congr _ _ _ _ _ _ (monic_unit_action _ _ _ _ _ hq d hR)).eqTrans ?_
    refine (monic_eval_scale _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans ?_
    exact (scalar_right_congr _ _ _ (monic_eval_at _ _ _ _ _ _ _).eqSymm).eqTrans
      (monic_unit_action _ _ _ _ _ hq hJ hr).eqSymm
  · unfold coeffActionMap
    ipra_enter [] with [hq,hF,hR,hJ,hr,root] using
      [subst_monicEval,subst_monicPower,subst_generatorPower,subst_monicEvalData,MonicBasis.subst_basis,pw]
    refine (monic_eval_at _ _ _ _ _ _ _).eqTrans ?_
    exact (monic_eval_mul_generator _ _ _ _ _ _ _ _ _ hq hF hR hJ hr root).eqTrans
      (mul_pair_congr _ _ _ _ (.eqRefl _) (monic_eval_at _ _ _ _ _ _ _).eqSymm)

theorem monic_eval_mul (q F R S J r s X A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (root : Γ ⊢[PRAAx] monicEval q J r s X F (generatorPower q F R S F) ≐ monicPower q J r s X F) :
    Γ ⊢[PRAAx] monicEval q J r s X F (monicMul q F R S A B) ≐
      monicMul q J r s (monicEval q J r s X F A) (monicEval q J r s X F B) := by
  have d := le_trans Common.one_le_two hF
  refine monic_eval_action _ _ _ _ _ _ _ _ _ _ _ hq d hJ ?_
  ipra_enter [hi] with [hq,hF,hR,hJ,hr,root,d] using
    [subst_monicEval,subst_monicPower,subst_generatorPower,pw]
  have pos := le_trans Common.one_le_two hq
  refine (monic_eval_congr _ _ _ _ _ _ (Coefficients.coeff_mul_comm _ _ _ _ _ _ pos d)).eqTrans ?_
  refine (monic_eval_congr _ _ _ _ _ _ (mul_pair_congr _ _ _ _
    (MonicBasis.generator_power _ _ _ (Syn.shift S) _ hq hF hR hi).eqSymm (.eqRefl _))).eqTrans ?_
  exact (monic_eval_mul_power _ _ _ _ _ _ _ _ _ _ hq hF hR hJ hr root).eqTrans
    (Coefficients.coeff_mul_comm _ _ _ _ _ _ pos hJ)

#print axioms monic_eval_mul_generator
#print axioms monic_eval_mul_power
#print axioms monic_eval_mul

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
