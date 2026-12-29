import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.SingleRankCorrectedGramNorms
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicEmbeddingSlackStage
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicExactEmbeddingCap
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule
import IPRADerivations.Analysis.Polynomials.RootFinding.Characteristic.GaussianCharacteristicRootSlackProduct
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianExactMonicSampleSeparation
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.SlackRemoval.GaussianRationalSlackRemoval
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.SlackRemoval.RationalClosure
import IPRADerivations.Foundations.GridScheduleAndSlackBounds

/-! # Delayed slack removal, dyadic solver grids, and shared-grid corrected Gram norms

Extracts and generalizes `TerminalGeneratorStage`, `TerminalGeneratorNorm`, and
`TerminalGeneratorSharedGrid` to arbitrary arity `n` strictly outside `GRH/` with
zero `GRH/` imports:
1. Delayed slack removal and dyadic grid mesh bounds:
   `gridMesh`, `slack_remove_late`, `gridMesh_paid`, `stageDenominator_funded`,
   `gridMesh_budget`, `gridMesh_large`, and `gridMesh_enough`.
2. `CorrectedGramData` shared monic solver grid methods (generalizing `gramCost` to
   an arbitrary parameter `K_gram`):
   `sampleList`, `clock`, `allowanceAt`, `fitsGrid`, `capsAt`, `commonClock`,
   `commonBudget`, `funded`, `commonCaps`, `commonUnitClock`, `commonUnitBudget`,
   `unitFunded`, `commonUnitCaps`, plus `norm_of_grid`, `scheduled`, `norms_of_grid`,
   `norms_of_scheduled_grid`, `signedArchimedean_of_scheduled_grid`,
   `log_of_scheduled_grid`, `unit_scheduled`, and `norms_of_scheduled_unit_grid`. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.SharedGridCorrectedGramNorms

open_ipra
open _root_.LeanProofs.IPRA.Analysis.GaussianCharacteristicRootSlackProduct (productSlack)
open _root_.LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds (unit unit_positive)
open _root_.LeanProofs.IPRA.Analysis.GaussianExactMonicSampleBounds
  (radius_positive samples samples_length)
open _root_.LeanProofs.IPRA.Analysis.GaussianExactMonicSampleSeparation (sourceRadius)
open _root_.LeanProofs.IPRA.Analysis.GaussianFactorBudget (power_monotone_length)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialMonicCompanion (rowShape)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalFiniteUpperProduct (factorsBounded)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalL1
  (rawDen rawGaussian raw_den_positive raw_represents)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded bounded_of_cleared)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalSeparatedDeflation (separation)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalSlackRemoval
  (precision slack slack_linear squaredNorm squaredRadius)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalVariableHornerBudget
  (denominator denominator_positive)
open _root_.LeanProofs.IPRA.Analysis.GaussianRootSchedule
  (binaryLength binary_length_correct)
open _root_.LeanProofs.IPRA.Analysis.GaussianScalarListedDiagonal (listBody)
open _root_.LeanProofs.IPRA.Analysis.RationalClosure (closure_aux)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (embed)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicEmbeddingDiagonal (sampledValues)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicEmbeddingSlackStage
  (norm_slack_of_approximate_values)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicEmbeddingStageCap
  (correctionList sampleError)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicExactEmbeddingCap
  (actual_root_rows polynomial residualNumerator stageDenominator)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm (norm)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarRows (ready shaped)
open _root_.LeanProofs.IPRA.Foundations.GridScheduleAndSlackBounds
  (mesh_budget_pair mesh_ge_budget mesh_ge_unit shared_triple_budget shared_triple_clock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Delayed slack removal and dyadic grid mesh
-- ============================================================================

/-- Dyadic grid mesh scaling a budget `P` by the precision unit `unit t`. -/
def gridMesh (P t : PTm n) : PTm n := succ P * unit t

/-- Remove slack at any later precision `t ≥ precision z A B C`. -/
theorem slack_remove_late (z A B C t : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (late : Γ ⊢[PRAAx] le (precision z A B C) t) (s : Γ ⊢[PRAAx] slack z A B C t) :
    Γ ⊢[PRAAx] bounded z A B := by
  have linear := le_trans (slack_linear z A B C t hB s) (add_le_add_left _ late)
  have h : Γ ⊢[PRAAx] le (squaredNorm z B) (squaredRadius z A) :=
    (lt_or_le (squaredRadius z A) (squaredNorm z B)).orE
      (closure_aux _ Prf.hyp0 linear.wk) Prf.hyp0
  exact bounded_of_cleared z (rawGaussian z) (rawDen z) A B (raw_den_positive z) hB
    (raw_represents z) h

/-- Adding `binaryLength E` to the precision clock pays for any request `E`. -/
theorem gridMesh_paid (P t E : PTm n) :
    Γ ⊢[PRAAx] le E (gridMesh P (t + binaryLength E)) := by
  have h := power_monotone_length (Γ := Γ) two (binaryLength E) (t + binaryLength E)
    Common.one_le_two (le_add_left _ _)
  exact le_trans (le_trans (binary_length_correct E).andE₁ h) (mesh_ge_unit P _)

/-- The monic stage denominator at clock `t + binaryLength E` always covers `E`. -/
theorem stageDenominator_funded (F G P Q m U V K t E : PTm n) :
    Γ ⊢[PRAAx] le E (stageDenominator F G P Q m U V K (t + binaryLength E)) :=
  gridMesh_paid _ _ _

/-- Joint budget pair for `gridMesh P t` against any positive denominator factor `v`. -/
theorem gridMesh_budget (P t v : PTm n) (hv : Γ ⊢[PRAAx] le one v) :
    Γ ⊢[PRAAx] le (unit t) (gridMesh P t) ⋏ le (P * unit t) (one * (gridMesh P t * v)) :=
  mesh_budget_pair P (unit t) v hv

/-- Any request `E ≤ P` is dominated by `gridMesh P t`. -/
theorem gridMesh_large (P t E : PTm n) (he : Γ ⊢[PRAAx] le E P) :
    Γ ⊢[PRAAx] le E (gridMesh P t) :=
  mesh_ge_budget P (unit t) E (unit_positive t) he

/-- `gridMesh P t` always dominates `unit t`. -/
theorem gridMesh_enough (P t : PTm n) : Γ ⊢[PRAAx] le (unit t) (gridMesh P t) :=
  mesh_ge_unit P (unit t)

#print axioms slack_remove_late
#print axioms gridMesh_paid
#print axioms stageDenominator_funded
#print axioms gridMesh_budget
#print axioms gridMesh_large
#print axioms gridMesh_enough

end LeanProofs.IPRA.Analysis.SharedGridCorrectedGramNorms

-- ============================================================================
-- Section 2: Shared monic solver grid methods on `CorrectedGramData`
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.GaussianCharacteristicRootSlackProduct (productSlack)
open _root_.LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds (unit unit_positive)
open _root_.LeanProofs.IPRA.Analysis.GaussianExactMonicSampleBounds
  (radius_positive samples samples_length)
open _root_.LeanProofs.IPRA.Analysis.GaussianExactMonicSampleSeparation (sourceRadius)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialMonicCompanion (rowShape)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalFiniteUpperProduct (factorsBounded)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalSeparatedDeflation (separation)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalSlackRemoval (precision)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalVariableHornerBudget
  (denominator denominator_positive)
open _root_.LeanProofs.IPRA.Analysis.GaussianScalarListedDiagonal (listBody)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets (GramRates toGramRates)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (embed)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicEmbeddingDiagonal (sampledValues)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicEmbeddingSlackStage
  (norm_slack_of_approximate_values)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicEmbeddingStageCap (sampleError correctionList)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicExactEmbeddingCap
  (actual_root_rows polynomial residualNumerator)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicScalarNorm (norm)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarRows (ready shaped)
open _root_.LeanProofs.IPRA.Analysis.SharedGridCorrectedGramNorms
  (gridMesh gridMesh_budget gridMesh_large slack_remove_late)
open _root_.LeanProofs.IPRA.Analysis.SignedPlaceReadingAndTransfer
  (placeCeilingBottom placeCeilingTop signedArchimedean)
open _root_.LeanProofs.IPRA.Foundations.GridScheduleAndSlackBounds
  (shared_triple_budget shared_triple_clock)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : CorrectedGramData n)

def sampleList (S : PTm n) : PTm n := samples (polynomial a.F a.degree) a.degree S

def clock (X U V K : PTm n) : PTm n :=
  precision (embed (norm a.F X a.degree)) (pw U a.degree) (pw V a.degree)
    (one + productSlack U V K a.degree)

def allowanceAt (X U V K J : PTm n) : PTm n :=
  sampleError a.F X a.degree (sourceRadius (polynomial a.F a.degree))
    (residualNumerator a.F a.degree) (U + K * V) J

def fitsGrid (X U V K J P t : PTm n) : Fm PTm n :=
  le (a.clock X U V K) t ⋏ le (a.allowanceAt X U V K J) P

def capsAt (X U V K P t : PTm n) : Fm PTm n :=
  factorsBounded listBody a.degree (sampledValues X a.degree (a.sampleList (gridMesh P t)))
    (U * _root_.LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds.unit t + K * V)
    (V * _root_.LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds.unit t)

/-- Deduce `a.normBound X U V` from separated approximate root samples on `gridMesh P t`. -/
theorem norm_of_grid (X U V K J P t : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (shape : Γ ⊢[PRAAx] rowShape X a.degree zero)
    (hv : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le one J)
    (gap : Γ ⊢[PRAAx] separation (a.sampleList (gridMesh P t)) J)
    (paid : Γ ⊢[PRAAx] a.fitsGrid X U V K J P t) (h : Γ ⊢[PRAAx] a.capsAt X U V K P t) :
    Γ ⊢[PRAAx] a.normBound X U V := by
  let S := gridMesh P t
  have pay := gridMesh_budget (Γ := Γ) P t
    (denominator (correctionList a.F X a.degree)) (denominator_positive _)
  have hS : Γ ⊢[PRAAx] le one S := le_trans (unit_positive _) pay.andE₁
  exact slack_remove_late _ _ _ _ t (pw_one_le hv a.degree) paid.andE₁
    (norm_slack_of_approximate_values a.F X a.degree (a.sampleList S)
      (sourceRadius (polynomial a.F a.degree)) (residualNumerator a.F a.degree) S U V J K one t
      (.andI hm (.andI (shaped _ _) shape))
      (samples_length _ _ _) (radius_positive _) hS hv hj (actual_root_rows _ _ _ hm hS) gap h
      (le_trans (mul_le_mul_right (_root_.LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds.unit t) paid.andE₂) pay.andE₂))

def commonClock (r K_gram : PTm n) (z : GramRates n) : PTm n :=
  a.clock a.D (z.gramNum a.columnCount r) (z.gramDen a.columnCount r) K_gram +
  a.clock a.G z.gammaNum z.gammaDen zero +
  a.clock a.Z z.volumeNum z.volumeDen zero

def commonBudget (r K_gram E J : PTm n) (z : GramRates n) : PTm n :=
  E + a.allowanceAt a.D (z.gramNum a.columnCount r) (z.gramDen a.columnCount r) K_gram J +
  a.allowanceAt a.G z.gammaNum z.gammaDen zero J +
  a.allowanceAt a.Z z.volumeNum z.volumeDen zero J

def funded (r K_gram J P t : PTm n) (z : GramRates n) : Fm PTm n :=
  a.fitsGrid a.D (z.gramNum a.columnCount r) (z.gramDen a.columnCount r) K_gram J P t ⋏
  a.fitsGrid a.G z.gammaNum z.gammaDen zero J P t ⋏
  a.fitsGrid a.Z z.volumeNum z.volumeDen zero J P t

def commonCaps (r K_gram P t : PTm n) (z : GramRates n) : Fm PTm n :=
  a.capsAt a.D (z.gramNum a.columnCount r) (z.gramDen a.columnCount r) K_gram P t ⋏
  a.capsAt a.G z.gammaNum z.gammaDen zero P t ⋏
  a.capsAt a.Z z.volumeNum z.volumeDen zero P t

/-- The shared schedule covers `E` and funds all three factor grids simultaneously. -/
theorem scheduled (r K_gram E J : PTm n) (z : GramRates n) :
    let P := a.commonBudget r K_gram E J z
    let t := a.commonClock r K_gram z
    Γ ⊢[PRAAx] le E (gridMesh P t) ⋏ a.funded r K_gram J P t z := by
  intro P t
  have hb := shared_triple_budget (Γ := Γ) E
    (a.allowanceAt a.D (z.gramNum a.columnCount r) (z.gramDen a.columnCount r) K_gram J)
    (a.allowanceAt a.G z.gammaNum z.gammaDen zero J)
    (a.allowanceAt a.Z z.volumeNum z.volumeDen zero J)
  have ht := shared_triple_clock (Γ := Γ)
    (a.clock a.D (z.gramNum a.columnCount r) (z.gramDen a.columnCount r) K_gram)
    (a.clock a.G z.gammaNum z.gammaDen zero)
    (a.clock a.Z z.volumeNum z.volumeDen zero)
  exact .andI (gridMesh_large P t E hb.andE₁)
    (.andI (.andI ht.andE₁ hb.andE₂.andE₁)
      (.andI (.andI ht.andE₂.andE₁ hb.andE₂.andE₂.andE₁)
        (.andI ht.andE₂.andE₂ hb.andE₂.andE₂.andE₂)))

/-- Derive all three factor `norms` on a single funded, separated monic solver grid. -/
theorem norms_of_grid (r K_gram J P t : PTm n) (z : GramRates n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (pos : Γ ⊢[PRAAx] z.positive)
    (hj : Γ ⊢[PRAAx] le one J)
    (gap : Γ ⊢[PRAAx] separation (a.sampleList (gridMesh P t)) J)
    (paid : Γ ⊢[PRAAx] a.funded r K_gram J P t z)
    (h : Γ ⊢[PRAAx] a.commonCaps r K_gram P t z) :
    Γ ⊢[PRAAx] a.norms r z := by
  have shape := ready a.modulus a.degree a.pairing a.columnCount (a.entryDegree + a.entryDegree) hm
  exact .andI
    (a.norm_of_grid a.D _ _ _ _ _ _ hm shape.andE₂.andE₂
      (gramRates_gram_positive z a.columnCount r pos) hj gap paid.andE₁ h.andE₁)
    (.andI
      (a.norm_of_grid a.G _ _ _ _ _ _ hm (shaped _ _) pos.andE₂.andE₂.andE₁
        hj gap paid.andE₂.andE₁ h.andE₂.andE₁)
      (a.norm_of_grid a.Z _ _ _ _ _ _ hm (shaped _ _) pos.andE₂.andE₂.andE₂
        hj gap paid.andE₂.andE₂ h.andE₂.andE₂))

/-- Combine `scheduled` and `norms_of_grid` into `le E (gridMesh P t) ⋏ a.norms r z`. -/
theorem norms_of_scheduled_grid (r K_gram E J : PTm n) (z : GramRates n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (pos : Γ ⊢[PRAAx] z.positive)
    (hj : Γ ⊢[PRAAx] le one J)
    (gap : Γ ⊢[PRAAx] separation (a.sampleList (gridMesh (a.commonBudget r K_gram E J z) (a.commonClock r K_gram z))) J)
    (h : Γ ⊢[PRAAx] a.commonCaps r K_gram (a.commonBudget r K_gram E J z) (a.commonClock r K_gram z) z) :
    let P := a.commonBudget r K_gram E J z
    let t := a.commonClock r K_gram z
    Γ ⊢[PRAAx] le E (gridMesh P t) ⋏ a.norms r z := by
  intro P t
  have hs := a.scheduled (Γ := Γ) r K_gram E J z
  exact .andI hs.andE₁ (a.norms_of_grid r K_gram J P t z hm pos hj gap hs.andE₂ h)

/-- Deduce `signedArchimedean` directly from separated factor caps on the shared solver grid. -/
theorem signedArchimedean_of_scheduled_grid (r K_gram E J S D : PTm n) (b : HeightBudget n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hD : Γ ⊢[PRAAx] le one D) (hj : Γ ⊢[PRAAx] le one J)
    (gap :
      let z := toGramRates b D (a.auxiliary r)
      Γ ⊢[PRAAx] separation (a.sampleList (gridMesh (a.commonBudget r K_gram E J z) (a.commonClock r K_gram z))) J)
    (h :
      let z := toGramRates b D (a.auxiliary r)
      Γ ⊢[PRAAx] a.commonCaps r K_gram (a.commonBudget r K_gram E J z) (a.commonClock r K_gram z) z) :
    let z := toGramRates b D (a.auxiliary r)
    let P := a.commonBudget r K_gram E J z
    let t := a.commonClock r K_gram z
    Γ ⊢[PRAAx] le E (gridMesh P t) ⋏ signedArchimedean (a.q r) S
      (placeCeilingTop D a.degree (b.padded.arch (a.auxiliary r)))
      (placeCeilingBottom D a.degree (b.padded.arch (a.auxiliary r))) := by
  intro z P t
  have hn := a.norms_of_scheduled_grid r K_gram E J z hm
    (_root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets.toGramRates_positive b D (a.auxiliary r) hD)
    hj gap h
  exact .andI hn.andE₁ (a.signedArchimedean_of_norms r S D b hm hD hn.andE₂)

/-- Deduce `logBound` directly from separated factor caps on the shared solver grid. -/
theorem log_of_scheduled_grid (r K_gram E J P_log D : PTm n) (b : HeightBudget n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hD : Γ ⊢[PRAAx] le one D) (hj : Γ ⊢[PRAAx] le one J)
    (nz : Γ ⊢[PRAAx] nonzero (a.q r))
    (gap :
      let z := toGramRates b D (a.auxiliary r)
      Γ ⊢[PRAAx] separation (a.sampleList (gridMesh (a.commonBudget r K_gram E J z) (a.commonClock r K_gram z))) J)
    (h :
      let z := toGramRates b D (a.auxiliary r)
      Γ ⊢[PRAAx] a.commonCaps r K_gram (a.commonBudget r K_gram E J z) (a.commonClock r K_gram z) z) :
    let z := toGramRates b D (a.auxiliary r)
    let P := a.commonBudget r K_gram E J z
    let t := a.commonClock r K_gram z
    Γ ⊢[PRAAx] le E (gridMesh P t) ⋏
      logBound (a.q r) P_log D (ZT.ofNat (a.degree * P_log) * b.padded.arch (a.auxiliary r)) := by
  intro z P t
  have hn := a.norms_of_scheduled_grid r K_gram E J z hm
    (_root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets.toGramRates_positive b D (a.auxiliary r) hD)
    hj gap h
  exact .andI hn.andE₁ (a.log_of_norms r P_log D b hm hD nz hn.andE₂)

def commonUnitClock (r K_gram : PTm n) (z : GramRates n) : PTm n :=
  a.clock a.D (z.gramNum a.columnCount r) (z.gramDen a.columnCount r) K_gram +
  a.clock a.G one one zero +
  a.clock a.Z one one zero

def commonUnitBudget (r K_gram E J : PTm n) (z : GramRates n) : PTm n :=
  E + a.allowanceAt a.D (z.gramNum a.columnCount r) (z.gramDen a.columnCount r) K_gram J +
  a.allowanceAt a.G one one zero J +
  a.allowanceAt a.Z one one zero J

def unitFunded (r K_gram J P t : PTm n) (z : GramRates n) : Fm PTm n :=
  a.fitsGrid a.D (z.gramNum a.columnCount r) (z.gramDen a.columnCount r) K_gram J P t ⋏
  a.fitsGrid a.G one one zero J P t ⋏
  a.fitsGrid a.Z one one zero J P t

def commonUnitCaps (r K_gram P t : PTm n) (z : GramRates n) : Fm PTm n :=
  a.capsAt a.D (z.gramNum a.columnCount r) (z.gramDen a.columnCount r) K_gram P t ⋏
  a.capsAt a.G one one zero P t ⋏
  a.capsAt a.Z one one zero P t

/-- The shared unit-correction schedule covers `E` and funds all three grids simultaneously. -/
theorem unit_scheduled (r K_gram E J : PTm n) (z : GramRates n) :
    let P := a.commonUnitBudget r K_gram E J z
    let t := a.commonUnitClock r K_gram z
    Γ ⊢[PRAAx] le E (gridMesh P t) ⋏ a.unitFunded r K_gram J P t z := by
  intro P t
  have hb := shared_triple_budget (Γ := Γ) E
    (a.allowanceAt a.D (z.gramNum a.columnCount r) (z.gramDen a.columnCount r) K_gram J)
    (a.allowanceAt a.G one one zero J)
    (a.allowanceAt a.Z one one zero J)
  have ht := shared_triple_clock (Γ := Γ)
    (a.clock a.D (z.gramNum a.columnCount r) (z.gramDen a.columnCount r) K_gram)
    (a.clock a.G one one zero)
    (a.clock a.Z one one zero)
  exact .andI (gridMesh_large P t E hb.andE₁)
    (.andI (.andI ht.andE₁ hb.andE₂.andE₁)
      (.andI (.andI ht.andE₂.andE₁ hb.andE₂.andE₂.andE₁)
        (.andI ht.andE₂.andE₂ hb.andE₂.andE₂.andE₂)))

/-- At nonnegative gamma and volume prices, unit caps on `G` and `Z` yield `a.norms` on one shared grid. -/
theorem norms_of_scheduled_unit_grid (r K_gram E J D : PTm n) (b : HeightBudget n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hD : Γ ⊢[PRAAx] le one D) (hj : Γ ⊢[PRAAx] le one J)
    (hg : Γ ⊢[PRAAx] zle (ZT.ofNat zero) b.gammaArch)
    (hv : Γ ⊢[PRAAx] zle (ZT.ofNat zero) b.volumeArch)
    (gap :
      let z := toGramRates b D (a.auxiliary r)
      Γ ⊢[PRAAx] separation (a.sampleList (gridMesh (a.commonUnitBudget r K_gram E J z) (a.commonUnitClock r K_gram z))) J)
    (h :
      let z := toGramRates b D (a.auxiliary r)
      Γ ⊢[PRAAx] a.commonUnitCaps r K_gram (a.commonUnitBudget r K_gram E J z) (a.commonUnitClock r K_gram z) z) :
    let z := toGramRates b D (a.auxiliary r)
    let P := a.commonUnitBudget r K_gram E J z
    let t := a.commonUnitClock r K_gram z
    Γ ⊢[PRAAx] le E (gridMesh P t) ⋏ a.norms r z := by
  intro z P t
  have hs := a.unit_scheduled (Γ := Γ) r K_gram E J z
  have pos := _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets.toGramRates_positive b D (a.auxiliary r) hD
  have shape := ready a.modulus a.degree a.pairing a.columnCount (a.entryDegree + a.entryDegree) hm
  have hgram : Γ ⊢[PRAAx] a.gramNormBound r z :=
    a.norm_of_grid a.D _ _ _ _ _ _ hm shape.andE₂.andE₂
      (gramRates_gram_positive z a.columnCount r pos) hj gap hs.andE₂.andE₁ h.andE₁
  have hG : Γ ⊢[PRAAx] a.normBound a.G one one :=
    a.norm_of_grid a.G _ _ _ _ _ _ hm (shaped _ _) (le_refl one) hj gap hs.andE₂.andE₂.andE₁ h.andE₂.andE₁
  have hZ : Γ ⊢[PRAAx] a.normBound a.Z one one :=
    a.norm_of_grid a.Z _ _ _ _ _ _ hm (shaped _ _) (le_refl one) hj gap hs.andE₂.andE₂.andE₂ h.andE₂.andE₂
  exact .andI hs.andE₁ (a.norms_of_unit_bounds r D b hD hg hv hgram hG hZ)

#print axioms norm_of_grid
#print axioms scheduled
#print axioms norms_of_grid
#print axioms norms_of_scheduled_grid
#print axioms signedArchimedean_of_scheduled_grid
#print axioms log_of_scheduled_grid
#print axioms unit_scheduled
#print axioms norms_of_scheduled_unit_grid

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
