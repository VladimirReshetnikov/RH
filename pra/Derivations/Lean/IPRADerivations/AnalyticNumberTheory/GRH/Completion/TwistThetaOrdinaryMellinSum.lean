import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryMellinBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryDirichletPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMellinTransposition
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightCutoffPayment

/-! Sum the full named ordinary Mellin columns on the original common
mesh, factoring the same compact Gamma quadrature from each column. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryMellinSum

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open ComplexLogarithmRemainder (re)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianGammaEulerHeadShift (shifted subst_shifted)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalRiemannRefinement (termsDistance subst_termsDistance sum_distance)
open GaussianEulerCompactPowerMajorant (majorant exponentRadius)
open TwistThetaRightCompactVariation (cellError cellErrorDenominator)
open TwistThetaRightRefinement (suffix subst_meshData)
open GaussianRationalMetric (distanceBounded qsub_canonical)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open TwistThetaCandidateReadback (primeCharacter)
open TwistThetaGaussianShiftIdentity (piBound)
open TwistThetaOrdinaryAmplitudes (plainBody plain_at)
open TwistThetaOrdinaryDirichletPrefix (powerBody powerData powerPrefix power_row subst_powerData)
open TwistThetaOrdinaryMellinBudget (uniform_column)
open TwistThetaRightCommonBudget (compactDen compactError)
open TwistThetaRightCommonInterval (fineStart)
open TwistThetaRightCommonQuadrature (compactQuadrature)
open TwistThetaRightCutoffPayment (gridDemand)
open TwistThetaRightDilatedCommonClock (coefficient)
open TwistThetaStripMellinTransposition (namedOrigin named_coefficient_first coefficientFirst column_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst fineStart [fact]
ipra_subst suffix [GaussianDominantPairAlgebra.subst_radiusPoint, subst_meshData]
ipra_subst compactQuadrature [subst_suffix, subst_fineStart, subst_shifted,
  one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
ipra_subst majorant [exponentRadius, GaussianCompactLogarithmBounds.subst_radius]
ipra_subst cellError [GaussianNamedInverseRate.subst_rateNumerator, GaussianNamedInverseRate.subst_rateDenominator,
  GaussianNamedSmallPerturbationTransport.subst_budgetDenominator, GaussianEulerCompactPowerVariation.subst_lipschitz,
  subst_majorant, TwistThetaGaussianParityVariation.subst_errorNumerator]
ipra_subst cellErrorDenominator [GaussianNamedInverseRate.subst_rateDenominator,
  GaussianNamedSmallPerturbationTransport.subst_budgetDenominator]
ipra_subst compactDen [subst_cellErrorDenominator, GaussianCoefficientNameBounds.subst_unit]
ipra_subst compactError [subst_cellErrorDenominator, subst_cellError, GaussianCoefficientNameBounds.subst_unit]

private theorem sum_payment (C P E T D A : PTm n)
    (hHead : Γ ⊢[PRAAx] le (num 4*gridDemand C P) E)
    (hTail : Γ ⊢[PRAAx] le (num 4*gridDemand C P) T)
    (hStage : Γ ⊢[PRAAx] le (two*(gridDemand C P*A)) D) :
    let F := T*E
    Γ ⊢[PRAAx] le ((C*((two*T+num 13*E)*D+A*F))*P) (num 3*(F*D)) := by
  intro F
  have head := mul_le_mul_right (two*T*D) hHead
  have tail := mul_le_mul_right (num 13*E*D) hTail
  have stage := mul_le_mul_right (two*F) hStage
  have budget : Γ ⊢[PRAAx] le (num 8*((C*((two*T+num 13*E)*D+A*F))*P)) (num 17*(F*D)) :=
    le_congr (by unfold gridDemand; ipra_ring) (by dsimp only [F]; ipra_ring)
      (add_le_add₂ (add_le_add₂ head tail) stage)
  apply Common.mul_cancel_le (show Γ ⊢[PRAAx] le one (num 8 : PTm n) by ipra_le!)
  exact le_trans budget (le_of_eq_add (d := num 7*(F*D)) (by ipra_ring))

private theorem plain_column (H C d V i z r w B : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] inst2 (GaussianRationalFubini.columnSumBody
      (TwistThetaRightTransposition.matrixBody plainBody TwistThetaStripMellinTransposition.namedPhaseBody)) i
      (pairT H (TwistThetaRightOriginGrid.gridData C d V one r zero z (TwistThetaRightPhase.gridData r w B V))) ≐
      qmul (primeCharacter d (succ i)) (TwistThetaRightNamedKernel.namedQuadrature H i V one r z r w B) := by
  have row := column_at (Γ := Γ) plainBody i H C d V one r zero z r w B hV
  rw [plain_at] at row
  let q := primeCharacter d (succ i)
  have e := TwistThetaTableCoefficientReadback.quadratic_coefficient_eq d (succ i) hd
  have hc : Γ ⊢[PRAAx] GaussianRationalHorner.canonical q :=
    GaussianRationalHorner.canonical_congr e (qsub_canonical _ _)
  exact row.eqTrans (qmul_congr (qmul_one_right q hc) (.eqRefl _))

/-- The literal completed-value Mellin grid differs from the product
of the common Gamma quadrature and the exact coefficient prefix by
at most three units of the native grid accuracy. -/
theorem named_origin_against_prefix (C W E T H d z r w B R P : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime d)
    (hW : Γ ⊢[PRAAx] le one W) (hE : Γ ⊢[PRAAx] le two E)
    (hT : Γ ⊢[PRAAx] le one T) (hCT : Γ ⊢[PRAAx] le C T) (hP : Γ ⊢[PRAAx] le one P)
    (hH : Γ ⊢[PRAAx] le (T*(E*fineStart C W)) H)
    (up : Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source w R B)
    (half : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source (shifted w B) R B two)
    (right : Γ ⊢[PRAAx] zle (re w) (ZT.ofNat B))
    (mesh : Γ ⊢[PRAAx] le (two*T*C*piBound z) W)
    (head : Γ ⊢[PRAAx] le (num 4*gridDemand C P) E) (tail : Γ ⊢[PRAAx] le (num 4*gridDemand C P) T)
    (stage : Γ ⊢[PRAAx] le (two*(gridDemand C P*compactError C E T (E*fineStart C W) R r r r r z))
      (compactDen (E*fineStart C W) r r r r)) :
    let V := E*fineStart C W
    let g := compactQuadrature C W E T V one r z r w B
    Γ ⊢[PRAAx] distanceBounded (namedOrigin plainBody H C d V one r zero z r w B)
      (qmul g (powerPrefix C d r w B)) (num 3) P := by
  intro V g
  let D := compactDen V r r r r
  let A := compactError C E T V R r r r r z
  let F := T*E
  let X := (two*T+num 13*E)*D+A*F
  let data := powerData d r w B
  let Q := coefficientFirst plainBody H C d V one r zero z r w B
  have hFact : Γ ⊢[PRAAx] le one (fact C) := Common.one_le_of_pos (Primes.fact_pos C)
  have hE' := le_trans Common.one_le_two hE
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos with [hE', hW, hFact] using [V, fineStart]
  have hCell : Γ ⊢[PRAAx] le one (TwistThetaRightCompactVariation.cellErrorDenominator r r r r V) :=
    positive_product _ _ (GaussianNamedInverseRate.denominator_positive V r r hV)
      (GaussianNamedSmallPerturbationTransport.denominator_positive r r (V*V) (by ipra_pos with [hV]))
  have hDen : Γ ⊢[PRAAx] le one (F*D) := by
    ipra_pos with [hE', hT, hV, hCell, unit_positive (Γ := Γ) r] using [F,D,compactDen]
  let cBody := GaussianRationalFubini.columnSumBody
    (TwistThetaRightTransposition.matrixBody plainBody TwistThetaStripMellinTransposition.namedPhaseBody)
  let x := pairT H (TwistThetaRightOriginGrid.gridData C d V one r zero z (TwistThetaRightPhase.gridData r w B V))
  let y := pairT g data
  have rows : Γ ⊢[PRAAx] termsDistance cBody (multiplyBody powerBody) C x y X (F*D) := by
    have hd' := LeanProofs.IPRA.AnalyticNumberTheory.Fermat.prime_shift hd
    ipra_enter [hi] with [hW,hE,hT,hCT,hH,up,half,right,mesh,hV,hDen]
      using [termsDistance,x,y,V,X,A,D,F,g,data,subst_powerData,subst_compactQuadrature,subst_compactError,subst_compactDen,
        TwistThetaRightOriginGrid.subst_gridData,TwistThetaRightPhase.subst_gridData,
        subst_fineStart,GaussianEulerUpperPowerCoefficients.subst_source,
        GaussianEulerLowerPowerCoefficients.subst_source,subst_shifted,piBound,GaussianNameBounds.subst_U]
    ipra_scope i sh Δ
    let c := primeCharacter (sh d) (succ i)
    let b := coefficient i (sh r) (sh w) (sh B)
    let v := sh E*fineStart (sh C) (sh W)
    let f := compactQuadrature (sh C) (sh W) (sh E) (sh T) v one (sh r) (sh z) (sh r) (sh w) (sh B)
    have e := uniform_column (sh C) (sh W) (sh E) (sh T) (sh H) i (sh z) (sh r)
      (sh w) (sh B) (sh R) hi hW hE hT hCT hH up half right mesh
    have near := GaussianRationalRoundedPower.multiply_distance_bound _ _ _ _ _ hDen
      (TwistThetaOriginalTruncation.character_unit (sh d) (succ i)) e
    have row := plain_column (sh H) (sh C) (sh d) v i (sh z) (sh r) (sh w) (sh B) hd'.wk hV
    have read := (multiply_body_at (Γ := Δ) powerBody f i (powerData (sh d) (sh r) (sh w) (sh B))).eqTrans
      (qmul_congr (.eqRefl _) (power_row i (sh d) (sh r) (sh w) (sh B)))
    have assoc := (qmul_associative (Γ := Δ) c b f).eqSymm.eqTrans (qmul_commutative (qmul c b) f)
    exact distance_congr row.eqSymm (assoc.eqTrans read.eqSymm) (.eqRefl _) (.eqRefl _) near
  have comparisons : Γ ⊢[PRAAx] distanceBounded Q (sum (multiplyBody powerBody) C y) (C*X) (F*D) :=
    sum_distance cBody (multiplyBody powerBody) C x y X (F*D) hDen rows
  have read := named_coefficient_first (Γ := Γ) plainBody H C d V one r zero z r w B
  have factor := sum_multiply (Γ := Γ) powerBody g C data
  exact distance_radius_mono _ _ _ _ _ _ hDen hP (sum_payment C P E T D A head tail stage)
    (distance_congr read.eqSymm factor (.eqRefl _) (.eqRefl _) comparisons)

#print axioms named_origin_against_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryMellinSum
