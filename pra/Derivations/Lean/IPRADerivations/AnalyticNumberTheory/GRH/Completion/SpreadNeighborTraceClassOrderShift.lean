import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassOrderPrecision

/-! Substitution through the operand-dependent clocks permits a single matrix estimate
under an internal bounded row quantifier. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrderEvaluation

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open SpreadNeighborCyclotomic (upperRoot binaryMesh binaryRoot omega mesh_positive order_samples)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_radius_mono)
open GaussianRationalHorner (qadd qmul canonical)
open GaussianRationalMetric (bounded distanceBounded qsub qnegative)
open GaussianRationalConjugation (point point_bound)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalReciprocal (bound_congr bounded_product_one bounded_product_one_left bounded_negative)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open TerminalVacuumQuadraticSpecialization (specialize normFactor)
open TerminalVacuumQuadraticCyclotomicProduct (observation remainder operandCap)
open TerminalVacuumCyclotomicComputedProduct (paidClock)
open CyclotomicProgramTable (cyclotomicDegree cyclotomicRow)
open GaussianPolynomialMonicCompanion (rowShape)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q a p r t : PTm n}

open TerminalVacuumCyclotomicMultiplication (coefficients)
open TerminalVacuumCyclotomicComputedProduct (observationCap coefficientBudget productCost)
open TerminalVacuumCyclotomicCofactorCap (subst_coefficientCap subst_evaluationCap subst_uniformCap)
open TerminalVacuumCyclotomicResidualClock (productDenominator factorDenominator reserve)
open TerminalVacuumCyclotomicSeparation (denominator precision)
open CharacterRootSeparation (separationDenominator separationPrecision)
open CyclotomicProgramTable (subst_cyclotomicDegree subst_cyclotomicRow)
open GaussianRootSchedule (subst_binaryLength)

ipra_subst separationDenominator [CharacterRootQuarterSeparation.halfTurnDenominator,
  CharacterRootQuarterFactors.separationFactor,PTm.subst_num,two,pw]
ipra_subst separationPrecision [subst_binaryLength,CharacterRootQuarterSeparation.halfTurnDenominator,
  CharacterRootQuarterFactors.separationFactor,CharacterRootQuarterProduct.fourthPowerBudget,
  CharacterRootComplement.complementProductBudget,CharacterRootPhaseCutoffs.productBudget,
  PTm.subst_num,two,pw]
ipra_subst reserve [subst_binaryLength,productDenominator,factorDenominator,denominator,
  subst_separationDenominator,subst_uniformCap,pw]
ipra_subst coefficients [GaussianPolynomialMonicCompanion.subst_values,
  RationalRowSpanGaussianEmbedding.subst_matrix,RationalGaussianEmbedding.subst_embed,
  RationalGaussianEmbedding.subst_scalarZero]
ipra_subst observationCap [subst_coefficientCap,TerminalVacuumCyclotomicPowers.cap,pw,PTm.subst_num,two]
ipra_subst coefficientBudget [subst_coefficientCap,subst_coefficients,
  RationalMonicSplitProduct.subst_productRemainder]
ipra_subst productCost [subst_observationCap,subst_coefficients,subst_evaluationCap,
  subst_coefficientBudget,CyclotomicRowsProductDecomposition.subst_productQuotient]
ipra_subst paidClock [TerminalVacuumCyclotomicNativeProduct.clock,
  TerminalVacuumCyclotomicResidualClock.clock,TerminalVacuumCyclotomicSeparation.clock,
  CharacterRootPhaseCutoffs.subst_phasePrecisionFloor,subst_separationPrecision,
  TerminalVacuumCyclotomicPowers.subst_clock,precision,denominator,subst_separationDenominator,
  subst_reserve,subst_binaryLength,subst_productCost,subst_cyclotomicRow,subst_cyclotomicDegree]
ipra_subst operandCap [subst_observationCap,subst_coefficients,subst_cyclotomicDegree]
ipra_subst bits [subst_binaryLength,price,subst_operandCap,PTm.subst_num]
ipra_subst clock [phaseFloor,subst_bits,subst_paidClock]

#print axioms subst_clock

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrderEvaluation
