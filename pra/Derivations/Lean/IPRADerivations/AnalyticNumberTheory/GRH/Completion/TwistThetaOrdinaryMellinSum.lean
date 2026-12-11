import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryMellinBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryDirichletPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMellinTransposition
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightCutoffPayment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightDirichletPrefix
import IPRADerivations.Core.RewriteTactics

/-! Sum the full named ordinary Mellin columns on the original common
mesh, factoring the same compact Gamma quadrature from each column. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryMellinSum

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open ComplexLogarithmRemainder (re)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianGammaEulerHeadShift (shifted subst_shifted)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum multiplyBody sum_multiply)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left)
open GaussianEulerCompactPowerMajorant (majorant exponentRadius)
open TwistThetaRightCompactVariation (cellError cellErrorDenominator)
open TwistThetaRightRefinement (suffix subst_meshData)
open GaussianRationalMetric (distanceBounded qsub_canonical)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open TwistThetaCandidateReadback (primeCharacter)
open TwistThetaGaussianShiftIdentity (piBound)
open TwistThetaOrdinaryAmplitudes (plainBody plain_at plain_unit_amplitudes)
open TwistThetaAmplitudes (unitAmplitudes subst_unitAmplitudes amplitude_at)
open TwistThetaRightDirichletPrefix (dirichletPrefix prefixBody prefixData subst_prefixData term_at)
open TwistThetaOrdinaryMellinColumn (HeadBound odd_head square_head)
open TwistThetaRightNamedKernel (namedQuadrature subst_namedData)
open TwistThetaOrdinaryDirichletPrefix (powerBody powerData powerPrefix power_row subst_powerData)
open TwistThetaOrdinaryMellinBudget (uniform_column_of_head)
open TwistThetaRightCommonBudget (compactDen compactError)
open TwistThetaRightCommonInterval (fineStart)
open TwistThetaRightCommonQuadrature (compactQuadrature)
open TwistThetaRightCutoffPayment (gridDemand)
open TwistThetaRightDilatedCommonClock (coefficient)
open TwistThetaStripMellinTransposition (namedOrigin named_coefficient_first coefficientFirst quadrature_at_column namedPhaseBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst fineStart [fact]
ipra_subst suffix [GaussianDominantPairAlgebra.subst_radiusPoint, subst_meshData]
ipra_subst compactQuadrature [subst_suffix, subst_fineStart, subst_shifted,
  one, PTm.subst_succ, PTm.subst_zero]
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

private theorem choose_head (E U k j r z w R B : PTm n)
    (hj : Γ ⊢[PRAAx] le j one) (hU : Γ ⊢[PRAAx] le one U)
    (cut : Γ ⊢[PRAAx] ((j ≐ one) ⋏ (U ≐ E)) ⋎ le ((num 120*U)*(num 120*U)) E)
    (half : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source (shifted w B) R B two) :
    HeadBound Γ E U k j r z r w B := by
  intro L V hL hV scale
  ipra_cases cut as [odd, paid] with [hj,hU,half,hL,hV,scale]
  · ipra_rcases odd as ⟨parity, same⟩
    ipra_rw [parity, same] using [namedQuadrature, GaussianRationalFiniteSum.subst_sum, subst_namedData]
    exact odd_head E k r z r w R B (le_congr (.eqRefl _) same hU) half L V hL hV scale
  · exact square_head E U k j r z r w R B hj hU paid half L V hL hV scale

/-- Sum the original columns for any unit amplitudes. The head can be
paid either by odd parity or by the common square-root cutoff. -/
theorem named_origin_dirichlet (f : PTm 2) (C W E T H d j x U z r w B R P : PTm n)
    (amp : Γ ⊢[PRAAx] unitAmplitudes f C x)
    (hj : Γ ⊢[PRAAx] le j one) (hU : Γ ⊢[PRAAx] le one U)
    (cut : Γ ⊢[PRAAx] ((j ≐ one) ⋏ (U ≐ E)) ⋎ le ((num 120*U)*(num 120*U)) E)
    (hW : Γ ⊢[PRAAx] le one W) (hE : Γ ⊢[PRAAx] le two E)
    (hT : Γ ⊢[PRAAx] le one T) (hCT : Γ ⊢[PRAAx] le C T) (hP : Γ ⊢[PRAAx] le one P)
    (hH : Γ ⊢[PRAAx] le (T*(E*fineStart C W)) H)
    (up : Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source w R B)
    (half : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source (shifted w B) R B two)
    (right : Γ ⊢[PRAAx] zle (re w) (ZT.ofNat B))
    (mesh : Γ ⊢[PRAAx] le (two*T*C*piBound z) W)
    (head : Γ ⊢[PRAAx] le (num 4*gridDemand C P) U) (tail : Γ ⊢[PRAAx] le (num 4*gridDemand C P) T)
    (stage : Γ ⊢[PRAAx] le (two*(gridDemand C P*compactError C E T (E*fineStart C W) R r r r r z))
      (compactDen (E*fineStart C W) r r r r)) :
    let V := E*fineStart C W
    let g := compactQuadrature C W E T V j r z r w B
    Γ ⊢[PRAAx] distanceBounded (namedOrigin f H C d V j r x z r w B)
      (qmul g (dirichletPrefix f C d x r w B)) (num 3) P := by
  intro V g
  let D := compactDen V r r r r
  let A := compactError C E T V R r r r r z
  let F := T*U
  let X := (two*T+num 13*U)*D+A*F
  let data := prefixData d x r w B
  let Q := coefficientFirst f H C d V j r x z r w B
  have hFact : Γ ⊢[PRAAx] le one (fact C) := Common.one_le_of_pos (Primes.fact_pos C)
  have hE' := le_trans Common.one_le_two hE
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos with [hE', hW, hFact] using [V, fineStart]
  have hCell : Γ ⊢[PRAAx] le one (TwistThetaRightCompactVariation.cellErrorDenominator r r r r V) :=
    positive_product _ _ (GaussianNamedInverseRate.denominator_positive V r r hV)
      (GaussianNamedSmallPerturbationTransport.denominator_positive r r (V*V) (by ipra_pos with [hV]))
  have hDen : Γ ⊢[PRAAx] le one (F*D) := by
    ipra_pos with [hU, hT, hV, hCell, unit_positive (Γ := Γ) r] using [F,D,compactDen]
  have comparisons : Γ ⊢[PRAAx] distanceBounded Q
      (sum (multiplyBody (prefixBody f)) C (pairT g data)) (C*X) (F*D) := by
    ipra_qsum_dist [hi] with [amp,hj,hU,cut,hW,hE,hT,hCT,hH,up,half,right,mesh,hV,hDen]
      using [Q,coefficientFirst,V,X,A,D,F,g,data,subst_prefixData,subst_compactQuadrature,
        subst_compactError,subst_compactDen,subst_unitAmplitudes,TwistThetaRightOriginGrid.subst_gridData,
        TwistThetaRightPhase.subst_gridData,subst_fineStart,GaussianEulerUpperPowerCoefficients.subst_source,
        GaussianEulerLowerPowerCoefficients.subst_source,subst_shifted,piBound,GaussianNameBounds.subst_U]
    ipra_scope i sh Δ
    simp only [X, A, D, V, subst_compactDen, subst_compactError, subst_fineStart, F,
      PTm.subst_mul, PTm.subst_add, PTm.subst_num, two, one,
      PTm.subst_succ, PTm.subst_zero] at hV hDen ⊢
    let c := qmul (primeCharacter (sh d) (succ i)) (inst2 f i (sh x))
    let b := coefficient i (sh r) (sh w) (sh B)
    let v := sh E*fineStart (sh C) (sh W)
    let G := compactQuadrature (sh C) (sh W) (sh E) (sh T) v (sh j) (sh r) (sh z) (sh r) (sh w) (sh B)
    have head₀ := choose_head (sh E) (sh U) i (sh j) (sh r) (sh z) (sh w) (sh R) (sh B) hj hU cut half
    have e := uniform_column_of_head (sh C) (sh W) (sh E) (sh T) (sh H) i (sh j) (sh U) (sh z) (sh r)
      (sh w) (sh B) (sh R) hj hU head₀ hi hW hE hT hCT hH up half right mesh
    have weight := bounded_product_one_left (le_refl one) (TwistThetaOriginalTruncation.character_unit (sh d) (succ i))
      (amplitude_at f (sh C) (sh x) i amp hi)
    have weight' : Δ ⊢[PRAAx] GaussianRationalMetric.bounded c one one :=
      bound_congr (.eqRefl _) (one_mul one) (.eqRefl _) weight
    have near := GaussianRationalRoundedPower.multiply_distance_bound c _ _ _ _ hDen weight' e
    have row := (TwistThetaRightTimeKernel.column_factor (Γ := Δ) f namedPhaseBody (sh H) (sh C) i (sh d)
      v (sh j) (sh r) (sh x) (sh z) (TwistThetaRightPhase.gridData (sh r) (sh w) (sh B) v)).eqTrans
        (qmul_congr (.eqRefl _) (quadrature_at_column (sh H) i v (sh j) (sh r) (sh z) (sh r) (sh w) (sh B) hV))
    have read := qmul_congr (.eqRefl G) (term_at (Γ := Δ) f i (sh d) (sh x) (sh r) (sh w) (sh B))
    have assoc := (qmul_associative (Γ := Δ) c b G).eqSymm.eqTrans (qmul_commutative (qmul c b) G)
    exact distance_congr row.eqSymm (assoc.eqTrans read.eqSymm) (.eqRefl _) (.eqRefl _) near
  have read := named_coefficient_first (Γ := Γ) f H C d V j r x z r w B
  have factor := sum_multiply (Γ := Γ) (prefixBody f) g C data
  exact distance_radius_mono _ _ _ _ _ _ hDen hP (sum_payment C P U T D A head tail stage)
    (distance_congr read.eqSymm factor (.eqRefl _) (.eqRefl _) comparisons)

theorem plain_prefix (C d r w B : PTm n) (hd : Γ ⊢[PRAAx] Primes.prime d) :
    Γ ⊢[PRAAx] dirichletPrefix plainBody C d zero r w B ≐ powerPrefix C d r w B := by
  have prime := LeanProofs.IPRA.AnalyticNumberTheory.Fermat.prime_shift hd
  ipra_qsum_congr [_hi] using [dirichletPrefix,powerPrefix,subst_powerData,subst_prefixData]
  ipra_scope i sh Δ
  have row := term_at (Γ := Δ) plainBody i (sh d) zero (sh r) (sh w) (sh B)
  unfold TwistThetaRightDirichletPrefix.term at row
  rw [plain_at] at row
  let q := primeCharacter (sh d) (succ i)
  have e := TwistThetaTableCoefficientReadback.quadratic_coefficient_eq (Γ := Δ) (sh d) (succ i) prime.wk
  have hc : Δ ⊢[PRAAx] GaussianRationalHorner.canonical q :=
    GaussianRationalHorner.canonical_congr e (qsub_canonical _ _)
  exact row.eqTrans ((qmul_congr (qmul_one_right q hc) (.eqRefl _)).eqTrans
    (power_row i (sh d) (sh r) (sh w) (sh B)).eqSymm)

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
  have close := named_origin_dirichlet plainBody C W E T H d one zero E z r w B R P
    (plain_unit_amplitudes C zero) (le_refl one) (le_trans Common.one_le_two hE)
    (.orI₁ (.andI (.eqRefl _) (.eqRefl _))) hW hE hT hCT hP hH up half right mesh head tail stage
  exact distance_congr (.eqRefl _) (qmul_congr (.eqRefl g) (plain_prefix C d r w B hd)) (.eqRefl _) (.eqRefl _) close

#print axioms named_origin_dirichlet
#print axioms named_origin_against_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryMellinSum
