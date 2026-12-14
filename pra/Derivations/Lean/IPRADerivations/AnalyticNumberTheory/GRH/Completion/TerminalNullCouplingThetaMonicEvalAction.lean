import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMonicEvalBasis
import IPRADerivations.Algebra.FiniteSeries.MapActionSum

/-! # Reducing an action identity to the monic basis

A fixed multiplier B acts after evaluation by Z as soon as this is true
on each of the F basis vectors. A scalar multiple of such a vector
contributes the same scalar multiple of the corresponding power of X. -/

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

theorem monic_eval_additive (q J r s X F : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffAdditive monicEvalBody q F J (monicEvalData q J r s X F) := by
  refine Prf.andI ((monic_eval_at _ _ _ _ _ _ _).eqTrans (monic_eval_zero _ _ _ _ _ _ hq)) ?_
  ipra_enter with [hq] using [subst_homAdd,subst_monicEvalData]
  unfold homAdd
  refine (monic_eval_at _ _ _ _ _ _ _).eqTrans ?_
  exact (monic_eval_add _ _ _ _ _ _ _ _ hq).eqTrans
    (sum_congr _ _ (monic_eval_at _ _ _ _ _ _ _).eqSymm (monic_eval_at _ _ _ _ _ _ _).eqSymm)

theorem monic_eval_action (q F R S J r s X B Z A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le one J)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift F) ⟶
      monicEval (Syn.shift q) (Syn.shift J) (Syn.shift r) (Syn.shift s) (Syn.shift X) (Syn.shift F)
        (monicMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
          (Syn.shift B) (MonicBasis.basis (Syn.shift q) (Syn.shift F) (var 0))) ≐
      monicMul (Syn.shift q) (Syn.shift J) (Syn.shift r) (Syn.shift s) (Syn.shift Z)
        (monicPower (Syn.shift q) (Syn.shift J) (Syn.shift r) (Syn.shift s) (Syn.shift X) (var 0)))) :
    Γ ⊢[PRAAx] monicEval q J r s X F (monicMul q F R S B A) ≐
      monicMul q J r s Z (monicEval q J r s X F A) := by
  have pos := le_trans Common.one_le_two hq
  have split := (mul_pair_congr q F R S (.eqRefl B) (basis_sum q F A hq)).eqTrans
    ((monic_scalar_right _ _ _ _ _ _ _ pos hF).eqTrans (one_product _ _ _ _ _ _ pos))
  refine (monic_eval_congr _ _ _ _ _ _ split.eqSymm).eqTrans ((monic_eval_at _ _ _ _ _ _ _).eqSymm.eqTrans ?_)
  refine map_action_sum monicEvalBody basisSumBody monicEvalTerm _ _ _ _ _ _ _ _ _ _ _ _ _ pos
    (monic_eval_additive _ _ _ _ _ _ pos) ?_
  ipra_enter [hi] with [pos,hF,hJ] using [subst_monicEvalData,subst_crossData]
  refine (monic_eval_at _ _ _ _ _ _ _).eqTrans ?_
  refine (monic_eval_congr _ _ _ _ _ _ ((mul_pair_congr _ _ _ _ (.eqRefl _) (basis_sum_at _ _ _ _)).eqTrans
    (monic_scalar_right _ _ _ _ _ _ _ pos hF))).eqTrans ?_
  refine (monic_eval_scale _ _ _ _ _ _ _ _ pos).eqTrans ?_
  refine (scalar_right_congr _ _ _ (rows.allOpen.wk.impE hi)).eqTrans ?_
  exact (monic_scalar_right _ _ _ _ _ _ _ pos hJ).eqSymm.eqTrans
    (mul_pair_congr _ _ _ _ (.eqRefl _) (monic_eval_term _ _ _ _ _ _ _).eqSymm)

#print axioms monic_eval_additive
#print axioms monic_eval_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
