import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightCommonBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightDirichletPrefix

/-! Factor the original right-edge grid as a finite Dirichlet prefix times one compact quadrature. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightGridFactor

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open ComplexLogarithmRemainder (re subst_re)
open GaussianCoefficientNameBounds (unit_positive subst_unit)
open GaussianEulerExponentCompactBounds (source subst_source)
open GaussianGammaEulerHeadShift (shifted subst_shifted)
open GaussianRationalHorner (positive_product qmul subst_qmul)
open GaussianRationalMetric (distanceBounded subst_distanceBounded)
open TwistThetaGaussianShiftIdentity (piBound)
open TwistThetaRightCommonBudget (compactError compactDen native_uniform_column)
open TwistThetaRightCommonInterval (fineStart)
open TwistThetaRightCommonQuadrature (compactQuadrature)
open TwistThetaRightDirichletPrefix (columnRates amplitudeCap dirichletPrefix origin_grid_against_prefix subst_coefficient)
open TwistThetaRightOriginGrid (originGrid)
open TwistThetaRightPhase (gridPhase gridData subst_gridData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst TwistThetaRightCommonInterval.fineStart [fact]
ipra_subst TwistThetaRightRefinement.suffix [GaussianDominantPairAlgebra.subst_radiusPoint,
  TwistThetaRightRefinement.subst_meshData, GaussianRationalFiniteSum.subst_sum, subst_qmul]
ipra_subst TwistThetaRightCommonQuadrature.compactQuadrature [subst_fineStart, subst_suffix, subst_shifted]
ipra_subst TwistThetaRightCompactVariation.cellErrorDenominator [GaussianNamedInverseRate.subst_rateDenominator,
  GaussianNamedSmallPerturbationTransport.subst_budgetDenominator]
ipra_subst TwistThetaRightCompactVariation.cellError [GaussianEulerCompactPowerVariation.subst_lipschitz,
  GaussianEulerCompactPowerMajorant.majorant, GaussianEulerCompactPowerMajorant.exponentRadius,
  GaussianNamedInverseRate.subst_rateNumerator, GaussianNamedInverseRate.subst_rateDenominator,
  GaussianNamedSmallPerturbationTransport.subst_budgetDenominator, TwistThetaGaussianParityVariation.subst_errorNumerator]
ipra_subst TwistThetaRightCommonBudget.compactDen [subst_cellErrorDenominator, subst_unit]
ipra_subst TwistThetaRightCommonBudget.compactError [subst_cellError, subst_cellErrorDenominator, subst_unit]
ipra_subst TwistThetaRightTimeKernel.quadrature [TwistThetaRightTimeKernel.subst_kernelData,
  GaussianRationalFiniteSum.subst_sum]

/-- The native grid splits into the literal Dirichlet prefix and one
shared fine quadrature, with all window, finite-mesh, and clock errors
included at one denominator. -/
theorem native_grid_factor (f : PTm 2) (H C W E T d j p q x z r t w B R M : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (hE : Γ ⊢[PRAAx] le two E) (hT : Γ ⊢[PRAAx] le one T)
    (hH : Γ ⊢[PRAAx] le (T*(E*fineStart C W)) H)
    (hs : Γ ⊢[PRAAx] source (shifted w B) R B E)
    (hj : Γ ⊢[PRAAx] le j one) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B))
    (mesh : Γ ⊢[PRAAx] le (two*T*C*piBound z) W)
    (amp : Γ ⊢[PRAAx] amplitudeCap f C x M) :
    let V := E*fineStart C W
    let D := compactDen V r t p q
    let F := T*(E*E)
    let A := (E*E+T)*D+compactError C E T V R r t p q z*F
    let Q := compactQuadrature C W E T V j q z t w B
    Γ ⊢[PRAAx] distanceBounded (originGrid f gridPhase H C d V j p x z (gridData r w B V))
      (qmul Q (dirichletPrefix f C d x r w B)) (C*(M*A)) (F*D) := by
  intro V D F A Q
  have hFact : Γ ⊢[PRAAx] le one (fact C) := Common.one_le_of_pos (Primes.fact_pos C)
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos with [hE, hW, hFact] using [V, fineStart]
  have hDen : Γ ⊢[PRAAx] le one (F*D) := by
    have d := positive_product _ _ (GaussianNamedInverseRate.denominator_positive V r t hV)
      (GaussianNamedSmallPerturbationTransport.denominator_positive p q (V*V) (by ipra_pos with [hV]))
    ipra_pos with [hE, hT, hV, d, unit_positive (Γ := Γ) r] using [F, D, compactDen]
  apply origin_grid_against_prefix f H C d V j p x z r w B Q M A (F*D) hDen amp
  unfold columnRates
  ipra_enter [hk] with [hW, hE, hT, hH, hs, hj, hw, mesh] using [V, Q, A, F, D, subst_fineStart, subst_quadrature,
    subst_compactQuadrature, subst_compactError, subst_compactDen, subst_source, subst_shifted, subst_gridData, subst_re,
    subst_coefficient, subst_distanceBounded, subst_qmul, subst_unit, GaussianNameBounds.subst_U]
  ipra_scope k sh Δ
  exact native_uniform_column (Γ := Δ) (sh C) (sh W) (sh E) (sh T) (sh H) k
    (sh j) (sh p) (sh q) (sh z) (sh r) (sh t) (sh w) (sh B) (sh R) hk hW hE hT hH hs hj hw mesh

#print axioms native_grid_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightGridFactor
