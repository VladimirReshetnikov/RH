import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityCommon

/-! Substitution for the native paired value and its explicit dyadic error numerator. -/

set_option autoImplicit false
set_option maxHeartbeats 230000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityCosts

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameBounds (U sample_bound)
open GaussianNameArithmetic (multiplyModulus multiplyData multiply_fast product_distance addData add_fast sum_distance)
open GaussianNameRingLaws (multiply_sample_error add_sample_error)
open GaussianRationalDistanceOrder (distance_triangle_same distance_congr)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalMetric (distanceBounded)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiSummand (sample)
open TerminalVacuumJacobiSigmaParityIndex (column)
open TerminalVacuumJacobiSigmaParityWaves (modeF pairF mode_name)
open TerminalVacuumJacobiSigmaParityRadial (cap)
open TerminalVacuumJacobiSigmaParityRaw (raw cost)
open TerminalVacuumJacobiSigmaParityBlock (blockF)
open TerminalVacuumJacobiSigmaParityNative (nativePair loss pair_name pair_error)
open TerminalVacuumJacobiSigmaParityProgram (parameters)
open TerminalVacuumJacobiSigmaParityTranspose (rawBody raw_at)
open TerminalVacuumJacobiSigmaParityCommon (original errorCost)
open LeanProofs.IPRA.Foundations.GapDecision (subst_zabs)
open TerminalVacuumJacobiSigmaParityIndex (norm)
open TerminalVacuumJacobiSigmaParityWaves (mode)
open TerminalVacuumJacobiTransitionName (subst_radialData subst_budget)
open TerminalVacuumJacobiNamedPhaseAdd (subst_data)
open TerminalVacuumJacobiSummand (subst_wave subst_phaseIndex subst_phaseOrder)
open GaussianNameArithmetic (subst_multiplyModulus subst_multiplyData subst_addData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst mode [TerminalVacuumJacobiSigmaParityWaves.denominator,subst_radialData,
  subst_phaseOrder,TerminalVacuumJacobiNamedPhaseAdd.subst_data,subst_multiplyData]
ipra_subst raw [TerminalVacuumJacobiSigmaParityIndex.norm,subst_zabs,subst_wave,subst_phaseIndex]
ipra_subst cost [TerminalVacuumJacobiSigmaParityIndex.norm,subst_zabs,subst_wave,subst_phaseOrder,subst_phaseIndex,
  TerminalVacuumJacobiSigmaParityWaves.denominator,subst_radialData,subst_budget,
  TerminalVacuumJacobiNamedPhaseAdd.subst_data,subst_multiplyModulus,GaussianNameBounds.subst_U,
  CharacterRootPhaseCutoffs.productBudget,pw]
ipra_subst nativePair [subst_multiplyData]
ipra_subst loss [subst_multiplyModulus,GaussianNameBounds.subst_U,TerminalVacuumJacobiSigmaParityRadial.subst_cap]

@[simp] theorem subst_column {m : ℕ} (σ : Fin n → PTm m) (odd : Bool) (x y : ZT n) :
    (column odd x y).subst σ = column odd (x.subst σ) (y.subst σ) := by
  cases odd <;> simp only [column,Bool.false_eq_true,if_false,if_true,
    ZT.subst_sub,ZT.subst_ofNat,one,PTm.subst_succ,PTm.subst_zero]

ipra_subst original [subst_addData,ZT.subst_add,subst_column]
ipra_subst errorCost [GaussianNameRingLaws.three,ZT.subst_add,subst_column]



end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityCosts
