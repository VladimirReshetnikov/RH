import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.SharedGridCorrectedGramNorms
import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalEulerDerivative
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalDeterminantRemainder
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerOrder
import IPRADerivations.Foundations.BezoutScheduleAndSeparationBounds

/-! # Bézout separability, coprime lower margins, and separable Gram solver grids

Extracts and generalizes `TerminalCrossInverse`, `TerminalCrossCoprime`, and
`TerminalCorrectedSamples.{vector,separable,companion,bezout,estimated,direct}` to
arbitrary arity `n` strictly outside `GRH/` with zero `GRH/` imports:
1. Polynomial Bézout inverses, cofactors, separability, and coprime derivative floors:
   `polyInverse`, `polyCofactor`, `polyCoprimeIdentity`, `coprimeCap`, `coprimeBudget`,
   `polyInverse_at_point`, `polyInverse_identity`, `polyInverse_separable`,
   `coprimeBudget_pos`, `coprime_enough`, and `coprime_point`.
2. `CorrectedGramData` separable-grid methods eliminating manual sample-separation
   hypotheses from `SharedGridCorrectedGramNorms`:
   `bezout`, `separableGap_pos`, `separable_sample_separation`, `estimated`, `direct`,
   `norms_of_separable_grid`, `signedArchimedean_of_separable_grid`, and
   `log_of_separable_grid`. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.BezoutSeparabilityAndGramGrid

open_ipra
open _root_.LeanProofs.IPRA.Analysis.GaussianCoefficientL1
  (subCoefficients subst_subCoefficients)
open _root_.LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds
  (bounded_radius_mono_one unit unit_positive)
open _root_.LeanProofs.IPRA.Analysis.GaussianExactMonicSampleSeparation
  (bezoutIdentity sourceRadius)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalDistanceOrder (distance_symmetric)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalEulerDerivative
  (eulerCoefficients euler_evaluation euler_length subst_eulerCoefficients)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalHorner
  (evaluate qadd qmul qzero subst_evaluate subst_qadd subst_qmul subst_qzero)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalLowerBounds (lower)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalLowerOrder (lower_mono)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric
  (bounded distanceBounded qsub)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMonicCompanion (difference_evaluation)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMonicReduction
  (constant constant_evaluation evaluate_congr reducedQuotient reducedRemainder
   reduction_evaluation subst_constant subst_reducedQuotient subst_reducedRemainder)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalPolynomialBuffers
  (appendZero append_evaluation subst_appendZero subst_zeros zeros zeros_evaluation zeros_length)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalPolynomialProduct
  (product product_evaluation product_length subst_product)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision
  (qadd_congr qmul_congr qone qone_canonical qsub_congr subst_qone)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalVariableHornerBudget
  (size subst_size)
open _root_.LeanProofs.IPRA.Analysis.GaussianReconstructedDerivativeBezout
  (derivative_floor_from_bezout)
open _root_.LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode_eq)
open _root_.LeanProofs.IPRA.Analysis.RationalDeterminantRemainder (horner)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicExactEmbeddingCap
  (polynomial residualNumerator)
open _root_.LeanProofs.IPRA.Foundations.BezoutScheduleAndSeparationBounds
  (coprime_budget_pos coprime_enough_of_pow)
open _root_.LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open _root_.LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Polynomial Bézout inverses and coprime lower margins
-- ============================================================================

def polyInverse (C m U s G d : PTm n) : Fm PTm n :=
  reducedRemainder C (product U G s d) m (s + d) ≐ constant qone m

def polyCofactor (C m U s G d : PTm n) : PTm n :=
  let H := reducedQuotient C (product U G s d) m (s + d)
  subCoefficients (zeros (length H)) H (length H)

def polyCoprimeIdentity (C G U V : PTm n) : Fm PTm n := .all
  (qadd (qmul (evaluate (Syn.shift U) (var 0)) (evaluate (Syn.shift C) (var 0)))
    (qmul (evaluate (Syn.shift V) (var 0)) (evaluate (Syn.shift G) (var 0))) ≐ qone)

def coprimeCap (C R : PTm n) : PTm n := one + size C R (length C)

def coprimeBudget (F m U V K : PTm n) : PTm n :=
  let R := sourceRadius (polynomial F m)
  let H := coprimeCap V R
  (one + one) * (two * H) + two * (H * K + residualNumerator F m * coprimeCap U R)

ipra_subst polyInverse [subst_reducedRemainder, subst_product, subst_constant, subst_qone]
ipra_subst polyCofactor [subst_reducedQuotient, subst_product, subst_subCoefficients, subst_zeros, subst_length]
ipra_subst polyCoprimeIdentity [Syn.subst_shift, Syn.shift_subst, subst_evaluate, subst_qmul, subst_qadd, subst_qone]
ipra_subst coprimeCap [subst_size, subst_length]

private theorem cancel (x y : PTm n) :
    Γ ⊢[PRAAx] qadd (qmul (qsub qzero y) x) (qadd (qmul x y) qone) ≐ qone := by
  ipra_gauss_eq

/-- Pointwise Bézout identity induced by a modular right-inverse remainder test. -/
theorem polyInverse_at_point (C m U s G d z : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hC : Γ ⊢[PRAAx] length C ≐ succ m)
    (monic : Γ ⊢[PRAAx] entry C zero ≐ qone)
    (hU : Γ ⊢[PRAAx] length U ≐ succ s) (hG : Γ ⊢[PRAAx] length G ≐ succ d)
    (h : Γ ⊢[PRAAx] polyInverse C m U s G d) :
    Γ ⊢[PRAAx] qadd (qmul (evaluate (polyCofactor C m U s G d) z) (evaluate C z))
      (qmul (evaluate U z) (evaluate G z)) ≐ qone := by
  let P := product U G s d
  let H := reducedQuotient C P m (s + d)
  have div := reduction_evaluation C P m (s + d) z hm hC monic (product_length U G s d)
  have r : Γ ⊢[PRAAx] evaluate (reducedRemainder C P m (s + d)) z ≐ qone :=
    (evaluate_congr h (.eqRefl z)).eqTrans
      ((constant_evaluation qone m z).eqTrans (recode_eq _ qone_canonical))
  have left := (difference_evaluation (Γ := Γ) (zeros (length H)) H (length H) z
    (zeros_length _) (.eqRefl _)).eqTrans (qsub_congr (zeros_evaluation _ _) (.eqRefl _))
  have right := (product_evaluation U G s d z hU hG).eqSymm.eqTrans
    (div.eqTrans (qadd_congr (.eqRefl _) r))
  exact (qadd_congr (qmul_congr left (.eqRefl _)) right).eqTrans (cancel _ _)

/-- Universal coprime identity induced by a modular right-inverse remainder test. -/
theorem polyInverse_identity (C m U s G d : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hC : Γ ⊢[PRAAx] length C ≐ succ m)
    (monic : Γ ⊢[PRAAx] entry C zero ≐ qone)
    (hU : Γ ⊢[PRAAx] length U ≐ succ s) (hG : Γ ⊢[PRAAx] length G ≐ succ d)
    (h : Γ ⊢[PRAAx] polyInverse C m U s G d) :
    Γ ⊢[PRAAx] polyCoprimeIdentity C G (polyCofactor C m U s G d) U := by
  unfold polyCoprimeIdentity
  ipra_enter with [hm, hC, monic, hU, hG, h] using
    [subst_length, subst_entry, subst_qone, subst_polyInverse, subst_polyCofactor]
  exact polyInverse_at_point _ _ _ _ _ _ _ hm hC monic hU hG h

/-- Derivative Bézout separability certificate from an inverse of the Euler derivative. -/
theorem polyInverse_separable (C m U s : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hC : Γ ⊢[PRAAx] length C ≐ succ m)
    (monic : Γ ⊢[PRAAx] entry C zero ≐ qone)
    (hU : Γ ⊢[PRAAx] length U ≐ succ s)
    (h : Γ ⊢[PRAAx] polyInverse C m U s (eulerCoefficients C m) m) :
    Γ ⊢[PRAAx] bezoutIdentity C (polyCofactor C m U s (eulerCoefficients C m) m) (appendZero U) := by
  unfold bezoutIdentity
  ipra_enter with [hm, hC, monic, hU, h] using
    [subst_length, subst_entry, subst_qone, subst_polyInverse, subst_polyCofactor,
     subst_eulerCoefficients, subst_appendZero]
  ipra_scope z sh Δ shifting [C, m, U, s]
  have eq := polyInverse_at_point C' m' U' s' _ m' z hm hC monic hU (euler_length _ _) h
  refine Prf.eqTrans (qadd_congr (.eqRefl _) ?_) eq
  have read := append_evaluation (Γ := Δ) U' z
  have mul := euler_evaluation C' m' z hC
  exact (qmul_congr read (.eqRefl _)).eqTrans
    ((_root_.LeanProofs.IPRA.Analysis.GaussianReciprocalHorner.qmul_associative _ _ _).eqTrans
      (qmul_congr (.eqRefl _) mul.eqSymm))

/-- Positivity of `coprimeBudget`. -/
theorem coprimeBudget_pos (F m U V K : PTm n) :
    Γ ⊢[PRAAx] le one (coprimeBudget F m U V K) :=
  coprime_budget_pos (coprimeCap V (sourceRadius (polynomial F m))) K
    (residualNumerator F m) (coprimeCap U (sourceRadius (polynomial F m))) (le_add_right _ _)

/-- A denominator dominating `K * B + 2 * B^m` covers `B`. -/
theorem coprime_enough (m B K D : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] le (K * B + two * pw B m) D) : Γ ⊢[PRAAx] le B D :=
  coprime_enough_of_pow m B K D hm hB h

/-- Pointwise lower bound on `z` from a coprime identity and a nearby approximate root. -/
theorem coprime_point (F m G U V K w z t : PTm n)
    (bezout : Γ ⊢[PRAAx] polyCoprimeIdentity (polynomial F m) G U V)
    (hw : Γ ⊢[PRAAx] bounded w (sourceRadius (polynomial F m)) one)
    (root : Γ ⊢[PRAAx] bounded (evaluate (polynomial F m) w) (residualNumerator F m) (unit t))
    (near : Γ ⊢[PRAAx] distanceBounded (evaluate G w) z K (unit t))
    (pay : Γ ⊢[PRAAx] le (coprimeBudget F m U V K) (unit t)) :
    Γ ⊢[PRAAx] lower z (one + one) (coprimeBudget F m U V K) := by
  let R := sourceRadius (polynomial F m)
  let H := coprimeCap V R
  have hH : Γ ⊢[PRAAx] le one H := le_add_right _ _
  have eq : Γ ⊢[PRAAx] qadd (qmul (evaluate U w) (evaluate (polynomial F m) w))
      (qmul (evaluate V w) (evaluate G w)) ≐ qone := by
    unfold polyCoprimeIdentity at bezout
    ipra_elim bezout at w using [subst_qadd, subst_qmul, subst_evaluate, subst_qone]
  have low := derivative_floor_from_bezout _ _ _ _ z (coprimeCap U R) H _ K (unit t)
    (unit_positive t) hH
    (bounded_radius_mono_one (le_add_left _ _) (horner U R w hw))
    (bounded_radius_mono_one (le_add_left _ _) (horner V R w hw)) root
    (distance_symmetric _ _ _ _ (unit_positive t) near) eq (le_trans (le_add_left _ _) pay)
  exact lower_mono z one (two * H) _ _ (Common.one_le_mul _ _ Common.one_le_two hH)
    (coprimeBudget_pos F m U V K) (le_congr (.eqRefl _) (one_mul _).eqSymm (le_add_right _ _)) low

#print axioms polyInverse_at_point
#print axioms polyInverse_identity
#print axioms polyInverse_separable
#print axioms coprimeBudget_pos
#print axioms coprime_enough
#print axioms coprime_point

end LeanProofs.IPRA.Analysis.BezoutSeparabilityAndGramGrid

-- ============================================================================
-- Section 2: Separable-grid methods on `CorrectedGramData`
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.BezoutSeparabilityAndGramGrid
  (polyCofactor polyInverse polyInverse_separable)
open _root_.LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds (unit_positive)
open _root_.LeanProofs.IPRA.Analysis.GaussianExactMonicSampleSeparation
  (bezoutIdentity exact_sample_separation requiredDenominator)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialMonicCompanion
  (monic_head monic_length rowShape values_length)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalEulerDerivative (eulerCoefficients)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalPolynomialBuffers (appendZero)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalSeparatedDeflation (separation)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalSlackRemoval (slack_removal_at)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets (GramRates toGramRates)
open _root_.LeanProofs.IPRA.Analysis.RationalDeterminantRemainder (coefficients)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (embed scalarZero)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicExactEmbeddingCap
  (norm_slack_at_exact_samples pairGap pair_gap_positive polynomial stageValueCaps)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicVandermondeResidual (coefficientRows)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.Analysis.RationalScalarRows (rows shaped)
open _root_.LeanProofs.IPRA.Analysis.SharedGridCorrectedGramNorms (gridMesh gridMesh_enough)
open _root_.LeanProofs.IPRA.Analysis.SignedPlaceReadingAndTransfer
  (placeCeilingBottom placeCeilingTop signedArchimedean)
open _root_.LeanProofs.IPRA.Foundations.BezoutScheduleAndSeparationBounds (succ_pred_of_one_le)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : CorrectedGramData n)

def vector (W : PTm n) : PTm n := coefficients (rows W a.degree) a.degree

def separable (W : PTm n) : Fm PTm n :=
  let C := polynomial a.F a.degree
  polyInverse C a.degree (a.vector W) (pred a.degree) (eulerCoefficients C a.degree) a.degree

def companion (W : PTm n) : PTm n :=
  let C := polynomial a.F a.degree
  polyCofactor C a.degree (a.vector W) (pred a.degree) (eulerCoefficients C a.degree) a.degree

def separableGap (W : PTm n) : PTm n := pairGap a.F (appendZero (a.vector W)) a.degree

def separableReq (W : PTm n) : PTm n :=
  requiredDenominator (polynomial a.F a.degree) (a.companion W) (appendZero (a.vector W)) a.degree

def samples (X W U V K : PTm n) : Fm PTm n :=
  stageValueCaps a.F X (a.companion W) (appendZero (a.vector W)) a.degree U V K (a.clock X U V K)

def separableBudget (r K_gram E W : PTm n) (z : GramRates n) : PTm n :=
  a.commonBudget r K_gram (E + a.separableReq W) (a.separableGap W) z

def separableClock (r K_gram : PTm n) (z : GramRates n) : PTm n :=
  a.commonClock r K_gram z

def separableCaps (r K_gram E W : PTm n) (z : GramRates n) : Fm PTm n :=
  a.commonCaps r K_gram (a.separableBudget r K_gram E W z) (a.separableClock r K_gram z) z

/-- Convert `a.separable W` into a Bézout identity for the monic modulus polynomial. -/
theorem bezout (W : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree)
    (h : Γ ⊢[PRAAx] a.separable W) :
    Γ ⊢[PRAAx] bezoutIdentity (polynomial a.F a.degree) (a.companion W) (appendZero (a.vector W)) := by
  let m := a.degree
  have back := succ_pred_of_one_le m hm
  exact polyInverse_separable _ m (a.vector W) (pred m) hm
    (monic_length (coefficientRows a.F m) m (embed scalarZero))
    (monic_head (coefficientRows a.F m) m (embed scalarZero))
    ((values_length _ m _).eqTrans back.eqSymm) h

/-- Positivity of the separability pair gap denominator. -/
theorem separableGap_pos (W : PTm n) : Γ ⊢[PRAAx] le one (a.separableGap W) :=
  pair_gap_positive a.F (appendZero (a.vector W)) a.degree

/-- Sample separation at any denominator `D ≥ separableReq W` from `a.separable W`. -/
theorem separable_sample_separation (W D : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (pay : Γ ⊢[PRAAx] le (a.separableReq W) D) :
    Γ ⊢[PRAAx] separation (a.sampleList D) (a.separableGap W) :=
  exact_sample_separation (polynomial a.F a.degree) (a.companion W) (appendZero (a.vector W))
    a.degree D
    (monic_length (coefficientRows a.F a.degree) a.degree (embed scalarZero))
    (monic_head (coefficientRows a.F a.degree) a.degree (embed scalarZero))
    hm hD (a.bezout W hm sep) pay

/-- Estimate `a.normBound X U V` directly from exact-sample caps and `a.separable W`. -/
theorem estimated (X W U V K : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hX : Γ ⊢[PRAAx] rowShape X a.degree zero)
    (hv : Γ ⊢[PRAAx] le one V) (sep : Γ ⊢[PRAAx] a.separable W)
    (h : Γ ⊢[PRAAx] a.samples X W U V K) :
    Γ ⊢[PRAAx] a.normBound X U V :=
  slack_removal_at _ _ _
    (one + _root_.LeanProofs.IPRA.Analysis.GaussianCharacteristicRootSlackProduct.productSlack U V K a.degree)
    (pw_one_le hv a.degree)
    (norm_slack_at_exact_samples a.F X _ _ a.degree U V K (a.clock X U V K)
      (.andI hm (.andI (shaped _ _) hX)) hv (a.bezout W hm sep) h)

/-- Direct norm bound on `a.q r` from exact-sample caps and `a.separable W`. -/
theorem direct (r W U V K : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hv : Γ ⊢[PRAAx] le one V) (sep : Γ ⊢[PRAAx] a.separable W)
    (h : Γ ⊢[PRAAx] a.samples (a.H r) W U V K) :
    Γ ⊢[PRAAx] bounded (embed (a.q r)) (pw U a.degree) (pw V a.degree) :=
  a.estimated (a.H r) W U V K hm (a.input_at r hm).andE₂.andE₂ hv sep h

/-- Derive all three factor `norms` on the scheduled separable solver grid with no gap premise. -/
theorem norms_of_separable_grid (r K_gram E W : PTm n) (z : GramRates n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (pos : Γ ⊢[PRAAx] z.positive)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (h : Γ ⊢[PRAAx] a.separableCaps r K_gram E W z) :
    let P := a.separableBudget r K_gram E W z
    let t := a.separableClock r K_gram z
    Γ ⊢[PRAAx] le E (gridMesh P t) ⋏ a.norms r z := by
  intro P t
  have hs := a.scheduled (Γ := Γ) r K_gram (E + a.separableReq W) (a.separableGap W) z
  have hS : Γ ⊢[PRAAx] le one (gridMesh P t) :=
    le_trans (unit_positive t) (gridMesh_enough P t)
  have gap := a.separable_sample_separation W (gridMesh P t) hm hS sep
    (le_trans (le_add_left _ _) hs.andE₁)
  exact .andI (le_trans (le_add_right _ _) hs.andE₁)
    (a.norms_of_grid r K_gram (a.separableGap W) P t z hm pos (a.separableGap_pos (Γ := Γ) W)
      gap hs.andE₂ h)

/-- Derive `signedArchimedean` on the scheduled separable solver grid with no gap premise. -/
theorem signedArchimedean_of_separable_grid (r K_gram E W S D : PTm n) (b : HeightBudget n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hD : Γ ⊢[PRAAx] le one D)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (h :
      let z := toGramRates b D (a.auxiliary r)
      Γ ⊢[PRAAx] a.separableCaps r K_gram E W z) :
    let z := toGramRates b D (a.auxiliary r)
    let P := a.separableBudget r K_gram E W z
    let t := a.separableClock r K_gram z
    Γ ⊢[PRAAx] le E (gridMesh P t) ⋏ signedArchimedean (a.q r) S
      (placeCeilingTop D a.degree (b.padded.arch (a.auxiliary r)))
      (placeCeilingBottom D a.degree (b.padded.arch (a.auxiliary r))) := by
  intro z P t
  have hn := a.norms_of_separable_grid r K_gram E W z hm
    (_root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets.toGramRates_positive b D (a.auxiliary r) hD)
    sep h
  exact .andI hn.andE₁ (a.signedArchimedean_of_norms r S D b hm hD hn.andE₂)

/-- Derive `logBound` on the scheduled separable solver grid with no gap premise. -/
theorem log_of_separable_grid (r K_gram E W P_log D : PTm n) (b : HeightBudget n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hD : Γ ⊢[PRAAx] le one D)
    (nz : Γ ⊢[PRAAx] nonzero (a.q r)) (sep : Γ ⊢[PRAAx] a.separable W)
    (h :
      let z := toGramRates b D (a.auxiliary r)
      Γ ⊢[PRAAx] a.separableCaps r K_gram E W z) :
    let z := toGramRates b D (a.auxiliary r)
    let P := a.separableBudget r K_gram E W z
    let t := a.separableClock r K_gram z
    Γ ⊢[PRAAx] le E (gridMesh P t) ⋏
      logBound (a.q r) P_log D (ZT.ofNat (a.degree * P_log) * b.padded.arch (a.auxiliary r)) := by
  intro z P t
  have hn := a.norms_of_separable_grid r K_gram E W z hm
    (_root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets.toGramRates_positive b D (a.auxiliary r) hD)
    sep h
  exact .andI hn.andE₁ (a.log_of_norms r P_log D b hm hD nz hn.andE₂)

#print axioms bezout
#print axioms separableGap_pos
#print axioms separable_sample_separation
#print axioms estimated
#print axioms direct
#print axioms norms_of_separable_grid
#print axioms signedArchimedean_of_separable_grid
#print axioms log_of_separable_grid

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
