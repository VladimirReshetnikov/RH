import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaShiftedEmbedding
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaQuarticEmbedding

/-! # Evaluate a cyclic packet at a power of the Fourier root

The source generator satisfies X^m = 1. Its evaluation at Z^h
preserves multiplication and sends the generator to Z^h. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold)
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cyclicPoint (q F R S Z m h : PTm n) :=
  monicEvalData q F R S (monicPower q F R S Z h) m
ipra_subst cyclicPoint [subst_monicEvalData,subst_monicPower]

theorem cyclic_hom (q F R S Z m h : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le two m)
    (root : Γ ⊢[PRAAx] monicPower q F R S Z m ≐ unit (monicPacket q F R S)) :
    Γ ⊢[PRAAx] coeffHom monicEvalBody q m (weightedRoot q one one) zero q F R S
      (cyclicPoint q F R S Z m h) := by
  refine monic_eval_weighted_hom _ _ _ _ _ _ _ _ _ hq hm hF hR ?_
  have pos := le_trans Common.one_le_two hq
  have sq := unit_square q F R S hq hF hR
  have norm := (scalar_right_congr q F one sq.eqSymm).eqTrans
    ((one_product _ _ _ _ _ _ pos).eqTrans sq)
  refine (root_power_period q F R S Z m h hq hF hR root).eqTrans ?_
  exact ((scalar_right_congr q F one norm).eqTrans norm).eqSymm

theorem cyclic_generator (q F R S Z m h : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le two m) :
    Γ ⊢[PRAAx] inst2 monicEvalBody (MonicBasis.basis q m one) (cyclicPoint q F R S Z m h) ≐
      monicPower q F R S Z h := by
  refine (monic_eval_at _ _ _ _ _ _ _).eqTrans ((monic_eval_basis _ _ _ _ _ _ _ hq hF hR hm).eqTrans ?_)
  exact (coeff_power_mul q F R S Z h one hq hF hR).eqSymm.eqTrans
    (coeff_power_congr _ _ _ _ (.eqRefl _) (Common.mul_one_right h))

#print axioms cyclic_hom
#print axioms cyclic_generator

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
