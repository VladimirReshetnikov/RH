import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMonicEvalMul
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightedRoot

/-! # The homomorphism of monic packets induced by a root

The target element X can be any root of the source relation in the
larger packet. In particular, the weighted binomial source only asks
for the identity X^F = p u in the target. -/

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

theorem monic_eval_hom (q F R S J r s X : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (root : Γ ⊢[PRAAx] monicEval q J r s X F (generatorPower q F R S F) ≐ monicPower q J r s X F) :
    Γ ⊢[PRAAx] coeffHom monicEvalBody q F R S q J r s (monicEvalData q J r s X F) := by
  have add := monic_eval_additive q J r s X F (le_trans Common.one_le_two hq)
  refine .andI add.andE₁ (.andI ?_ (.andI add.andE₂ ?_))
  · exact (monic_eval_at _ _ _ _ _ _ _).eqTrans
      (monic_eval_unit _ _ _ _ _ _ _ _ hq (le_trans Common.one_le_two hF) hR hJ hr)
  · ipra_enter with [hq,hF,hR,hJ,hr,root] using
      [subst_homMul,subst_monicEvalData,subst_monicEval,subst_generatorPower,subst_monicPower,pw]
    unfold homMul
    refine (monic_eval_at _ _ _ _ _ _ _).eqTrans ?_
    exact (monic_eval_mul _ _ _ _ _ _ _ _ _ _ hq hF hR hJ hr root).eqTrans
      (mul_pair_congr _ _ _ _ (monic_eval_at _ _ _ _ _ _ _).eqSymm (monic_eval_at _ _ _ _ _ _ _).eqSymm)

theorem monic_eval_weighted_root (q p F S u J r s X : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F)
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J)) :
    Γ ⊢[PRAAx] monicEval q J r s X F (generatorPower q F (weightedRoot q p u) S F) ≐
      scalarVector q J p (scalarVector q J u (unit (monicPacket q J r s))) := by
  have pos := le_trans Common.one_le_two hq
  have base := le_trans Common.one_le_two hF
  refine (monic_eval_congr _ _ _ _ _ _ (weighted_root_power q p F S u hq hF)).eqTrans ?_
  refine (monic_eval_scale _ _ _ _ _ _ _ _ pos).eqTrans (scalar_right_congr _ _ _ ?_)
  refine (monic_eval_scale _ _ _ _ _ _ _ _ pos).eqTrans (scalar_right_congr _ _ _ ?_)
  exact monic_eval_unit _ _ _ _ _ _ _ _ hq base (weighted_root_lt _ _ _ _ pos base) hJ hr

theorem monic_eval_weighted_hom (q p F S u J r s X : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F)
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (root : Γ ⊢[PRAAx] monicPower q J r s X F ≐
      scalarVector q J p (scalarVector q J u (unit (monicPacket q J r s)))) :
    Γ ⊢[PRAAx] coeffHom monicEvalBody q F (weightedRoot q p u) S q J r s (monicEvalData q J r s X F) :=
  monic_eval_hom _ _ _ _ _ _ _ _ hq hF
    (weighted_root_lt _ _ _ _ (le_trans Common.one_le_two hq) (le_trans Common.one_le_two hF)) hJ hr
    ((monic_eval_weighted_root _ _ _ _ _ _ _ _ _ hq hF hJ hr).eqTrans root.eqSymm)

#print axioms monic_eval_hom
#print axioms monic_eval_weighted_root
#print axioms monic_eval_weighted_hom

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
