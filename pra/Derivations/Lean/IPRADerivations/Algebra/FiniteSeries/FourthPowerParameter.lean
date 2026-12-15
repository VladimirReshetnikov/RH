import IPRADerivations.Algebra.FiniteSeries.FourthPowerExtension
import IPRADerivations.Algebra.FiniteSeries.QuarticParameter

/-! # Generator and ramification equation after fourth-power substitution -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot subst_weightedRoot)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients]

theorem fourth_generator (q p D s t u δ : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D) :
    Γ ⊢[PRAAx] inst2 quarticEmbedding (basis q D one) (fourthData q p D s t u δ) ≐
      fourthParameter q p D s t u δ := by
  let J := two*D
  let r := translatedRelation q p D u δ
  let T := fourthRelation q p D s u δ
  let x := squareData q J r s t zero
  have pos := le_trans Common.one_le_two hq
  have hJ := doubled_degree D (le_trans Common.one_le_two hD)
  have hr := translated_relation_lt q p D u δ pos
  have hom := (square_split_linear q J r s t zero hq hJ hr).andE₁.andE₂.andE₂.andE₁
  have scale := monic_eval_scales q (two*J) T t (squareParameter q J T t zero) J pos
  refine (coeff_chain_at packedEvalBody packedEvalBody _ _ x).eqTrans ?_
  refine (congrInst2 packedEvalBody (translated_generator q p D s u δ hq hD) (.eqRefl _)).eqTrans ?_
  refine (coeff_map_add _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans (sum_congr _ _ ?_ ?_)
  · refine (coeff_map_power _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
    exact coeff_power_congr _ _ _ _ (square_generator q J r s t zero hq hJ) (.eqRefl _)
  · exact (coeff_map_scale _ _ _ _ _ _ _ _ _ (hom_nat_scale_at _ _ _ _ _ _ δ scale)).eqTrans
      (scalar_right_congr _ _ _ hom.andE₂.andE₁)

theorem fourth_parameter_power (q p D s t u δ : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D) :
    let K := two*(two*D)
    let T := fourthRelation q p D s u δ
    let X := fourthParameter q p D s t u δ
    Γ ⊢[PRAAx] coeffPower q K T t X D ≐ coeffScale q K p (coeffScale q K u (coeffUnit q K T t)) := by
  intro K T X
  let R := weightedRoot q p u
  let x := fourthData q p D s t u δ
  have pair := fourth_split_linear q p D zero s t u δ hq hD
  have hom := pair.andE₁.andE₂.andE₂.andE₁
  have scale := pair.andE₂.andE₂
  refine (coeff_power_congr _ _ _ _ (fourth_generator q p D s t u δ hq hD).eqSymm (.eqRefl D)).eqTrans ?_
  refine (coeff_map_power quarticEmbedding q D R zero q K T t x _ D hom).eqSymm.eqTrans ?_
  refine (congrInst2 quarticEmbedding (weighted_root_power q p D zero u hq hD) (.eqRefl x)).eqTrans ?_
  refine (coeff_map_scale _ _ _ _ _ _ _ _ _ (hom_nat_scale_at _ _ _ _ _ _ p scale)).eqTrans ?_
  exact scalar_right_congr _ _ _ ((coeff_map_scale _ _ _ _ _ _ _ _ _
    (hom_nat_scale_at _ _ _ _ _ _ u scale)).eqTrans (scalar_right_congr _ _ _ hom.andE₂.andE₁))

#print axioms fourth_generator
#print axioms fourth_parameter_power

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
