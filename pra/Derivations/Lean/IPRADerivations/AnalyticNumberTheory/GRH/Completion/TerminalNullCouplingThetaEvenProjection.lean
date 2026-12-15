import IPRADerivations.Algebra.FiniteAlgebra.Monic.EvenVector
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrobenius
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingMonicBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMonicEvalBasis
import IPRADerivations.Algebra.FiniteSeries.ShiftedRetraction

/-! # The additive projection along a quadratic generator

Keep the even coefficients in the extension and evaluate the resulting
polynomial at U in the base. In particular γ^(2i) maps to U^i and
γ^(2i+1) maps to zero for i below the degree of the base. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
export LeanProofs.IPRA.Algebra.FiniteAlgebra (evenRows evenVector subst_evenVector even_vector_at even_vector_zero
  even_vector_add even_vector_scale even_vector_basis even_vector_odd)
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open TerminalRowMultiplicity (digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def evenData (q D R S U : PTm n) := monicEvalData q D R S U D
ipra_subst evenData [subst_monicEvalData]

def evenRetraction : PTm 2 :=
  let D := sndT (sndT (var 1))
  inst2 monicEvalBody (evenVector D (var 0)) (var 1)

theorem even_retraction_at (q D R S U A : PTm n) :
    Γ ⊢[PRAAx] inst2 evenRetraction A (evenData q D R S U) ≐
      monicEval q D R S U D (evenVector D A) := by
  unfold evenData monicEvalData packedEvalData
  ipra_eval [evenRetraction,subst_inst2,subst_evenVector,subst_packedEval]

theorem even_additive (q D R S U : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffAdditive evenRetraction q (two*D) D (evenData q D R S U) := by
  refine Prf.andI ?_ ?_
  · refine (even_retraction_at _ _ _ _ _ _).eqTrans ?_
    exact (monic_eval_congr _ _ _ _ _ _ (even_vector_zero q D)).eqTrans
      (monic_eval_zero _ _ _ _ _ _ hq)
  · ipra_enter with [hq] using [subst_homAdd,subst_evenData]
    unfold homAdd
    refine (even_retraction_at _ _ _ _ _ _).eqTrans ?_
    refine (monic_eval_congr _ _ _ _ _ _ (even_vector_add _ _ _ _)).eqTrans ?_
    exact (monic_eval_add _ _ _ _ _ _ _ _ hq).eqTrans
      (sum_congr _ _ (even_retraction_at _ _ _ _ _ _).eqSymm (even_retraction_at _ _ _ _ _ _).eqSymm)

theorem even_scale (q D R S U : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] homNatScale evenRetraction q (two*D) q D (evenData q D R S U) := by
  unfold homNatScale homScale
  ipra_enter with [hq] using [subst_inst2,subst_coeffScale,subst_evenData]
  refine (even_retraction_at _ _ _ _ _ _).eqTrans ?_
  refine (monic_eval_congr _ _ _ _ _ _ (even_vector_scale _ _ _ _)).eqTrans ?_
  exact (monic_eval_scale _ _ _ _ _ _ _ _ hq).eqTrans
    (scalar_right_congr _ _ _ (even_retraction_at _ _ _ _ _ _).eqSymm)

theorem even_power (q D R S r s U i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hr : Γ ⊢[PRAAx] lt r (pw q (two*D)))
    (hi : Γ ⊢[PRAAx] lt i D) :
    Γ ⊢[PRAAx] inst2 evenRetraction (generatorPower q (two*D) r s (two*i)) (evenData q D R S U) ≐
      monicPower q D R S U i := by
  have hJ := le_congr (Common.mul_one_right two) (.eqRefl _) (mul_le_mul_left two hD)
  have e := MonicBasis.generator_power q _ r s _ hq hJ hr (Order.mul_lt_mul_left Common.one_le_two hi)
  refine (congrInst2 evenRetraction e (.eqRefl _)).eqTrans ((even_retraction_at _ _ _ _ _ _).eqTrans ?_)
  exact (monic_eval_congr _ _ _ _ _ _ (even_vector_basis _ _ _ hq)).eqTrans
    (monic_eval_basis _ _ _ _ _ _ _ hq hD hR hi)

theorem odd_power (q D R S r s U i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hr : Γ ⊢[PRAAx] lt r (pw q (two*D))) (hi : Γ ⊢[PRAAx] lt i D) :
    Γ ⊢[PRAAx] inst2 evenRetraction (generatorPower q (two*D) r s (two*i+one))
      (evenData q D R S U) ≐ digitRows q D zero := by
  have hJ := le_congr (Common.mul_one_right two) (.eqRefl _) (mul_le_mul_left two hD)
  have bound : Γ ⊢[PRAAx] lt (two*i+one) (two*D) :=
    lt_congr (congrAdd (mul_comm _ _) (.eqRefl _)) (mul_comm _ _) (Order.mul_add_lt_mul hi (le_refl two))
  have e := MonicBasis.generator_power q _ r s _ hq hJ hr bound
  refine (congrInst2 evenRetraction e (.eqRefl _)).eqTrans ((even_retraction_at _ _ _ _ _ _).eqTrans ?_)
  exact (monic_eval_congr _ _ _ _ _ _ (even_vector_odd _ _ _ hq)).eqTrans
    (monic_eval_zero _ _ _ _ _ _ (le_trans Common.one_le_two hq))

#print axioms even_retraction_at
#print axioms even_additive
#print axioms even_scale
#print axioms even_power
#print axioms odd_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
