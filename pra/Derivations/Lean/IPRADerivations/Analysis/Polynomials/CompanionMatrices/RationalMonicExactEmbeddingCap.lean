import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicEmbeddingCofinalCap
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianExactMonicSampleSeparation

/-! # Pay the original scalar norm on the literal monic solver's samples -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMonicExactEmbeddingCap

open_ipra
open GaussianCharacteristicDeterminantRootReceiver (root_product_bounds_of_determinant)
open GaussianCharacteristicDeterminantProduct (rootProductBounds)
open GaussianCharacteristicRootSlackProduct (productSlack subst_productSlack)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianExactMonicSampleBounds (samples samples_length sample_residual subst_samples radius_positive)
open GaussianExactMonicSampleSeparation
  (bezoutIdentity subst_bezoutIdentity sourceRadius subst_sourceRadius derivativeDenominator subst_derivativeDenominator
    derivative_denominator_positive requiredDenominator subst_requiredDenominator exact_sample_radius exact_sample_separation)
open GaussianPolynomialMonicCompanion (monicValues monic_length monic_head subst_monicValues)
open GaussianPolynomialMonicNorm (input subst_input)
open GaussianRationalFiniteUpperProduct (factorsBounded subst_factorsBounded)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (subst_bounded)
open GaussianRationalSlackRemoval (slack slack_removal)
open GaussianRationalStability (point_bound_at)
open GaussianRationalVariableHornerBudget (denominator denominator_positive)
open GaussianReconstructedRootSeparation (gapDenominator subst_gapDenominator)
open GaussianSampledRootBezoutFloor (polynomialError)
open GaussianScalarListedDiagonal (listBody)
open RationalGaussianEmbedding (embed scalarZero subst_embed subst_scalarZero)
open RationalMonicEmbeddingCofinalCap (subst_sampleError)
open RationalMonicEmbeddingDiagonal (sampledValues subst_sampledValues)
open RationalMonicEmbeddingSlackStage (norm_slack_of_approximate_values)
open RationalMonicEmbeddingStageCap (correctionList sampleError)
open RationalMonicEmbeddingUniformResidual (rootRows)
open RationalMonicScalarNorm (norm norm_embedding embeddedMatrix subst_norm)
open RationalMonicVandermondeResidual (coefficientRows subst_coefficientRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "entry" => Foundations.MasterCertificate.entry

def polynomial (F m : PTm n) : PTm n := monicValues (coefficientRows F m) m (embed scalarZero)
def residualNumerator (F m : PTm n) : PTm n := polynomialError m (sourceRadius (polynomial F m)) one
def pairGap (F Q m : PTm n) : PTm n :=
  gapDenominator m (sourceRadius (polynomial F m)) (derivativeDenominator (polynomial F m) Q)
def determinantCost (F G Q m U V K : PTm n) : PTm n :=
  sampleError F G m (sourceRadius (polynomial F m)) (residualNumerator F m) (U+K*V) (pairGap F Q m)
def stageBase (F G P Q m U V K : PTm n) : PTm n :=
  succ (requiredDenominator (polynomial F m) P Q m+determinantCost F G Q m U V K)
def stageDenominator (F G P Q m U V K t : PTm n) : PTm n :=
  stageBase F G P Q m U V K*unit t

ipra_subst polynomial
ipra_subst residualNumerator [polynomialError]
ipra_subst pairGap
ipra_subst determinantCost
ipra_subst stageBase
ipra_subst stageDenominator

private theorem pair_gap_positive (F Q m : PTm n) : Γ ⊢[PRAAx] le one (pairGap F Q m) := by
  let C := polynomial F m
  have pos : Γ ⊢[PRAAx] le one (sourceRadius C+sourceRadius C) :=
    le_trans (radius_positive _) (le_add_right _ _)
  have pow := pw_one_le pos m
  exact positive_product _ _ (derivative_denominator_positive C Q) (positive_product _ _ (positive_product _ _ pow pow) pow)

private theorem stage_payments (F G P Q m U V K t : PTm n) :
    let D := stageDenominator F G P Q m U V K t
    Γ ⊢[PRAAx] le one D ⋏
      (le (requiredDenominator (polynomial F m) P Q m) D ⋏
        le (determinantCost F G Q m U V K*unit t) (one*(D*denominator (correctionList F G m)))) := by
  let B := stageBase F G P Q m U V K
  let D := stageDenominator F G P Q m U V K t
  let E := determinantCost F G Q m U V K
  have hB : Γ ⊢[PRAAx] le one B := Order.succ_le_succ (zero_le _)
  have hB_D : Γ ⊢[PRAAx] le B D :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left B (unit_positive t))
  have hReq : Γ ⊢[PRAAx] le (requiredDenominator (polynomial F m) P Q m) B :=
    le_trans (le_add_right _ _) (le_succ_self _)
  have hCost : Γ ⊢[PRAAx] le E B := le_trans (le_add_left _ _) (le_succ_self _)
  have hD : Γ ⊢[PRAAx] le D (one*(D*denominator (correctionList F G m))) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left D (denominator_positive _))
  exact .andI (le_trans hB hB_D) (.andI (le_trans hReq hB_D)
    (le_trans (mul_le_mul_right (unit t) hCost) hD))

theorem actual_root_rows (F m D : PTm n)
    (hDegree : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one D) :
    let C := polynomial F m
    Γ ⊢[PRAAx] rootRows F m (samples C m D) (sourceRadius C) (residualNumerator F m) D := by
  let C := polynomial F m
  unfold rootRows
  ipra_enter [hi] with [hDegree, hD]
    using [C, subst_polynomial, subst_samples, subst_sourceRadius, subst_residualNumerator,
      subst_monicValues, subst_coefficientRows, subst_embed, subst_scalarZero,
      Foundations.MasterCertificate.subst_entry, GaussianRationalHorner.subst_evaluate, subst_bounded]
  let F₁ := Syn.shift F
  let m₁ := Syn.shift m
  let D₁ := Syn.shift D
  let C₁ := polynomial F₁ m₁
  let L := samples C₁ m₁ D₁
  let data := coefficientRows F₁ m₁
  let Δ := lt (var 0) m₁ :: Γ.map Fm.shift
  have len := monic_length (Γ := Δ) data m₁ (embed scalarZero)
  have head := monic_head (Γ := Δ) data m₁ (embed scalarZero)
  have bounds := exact_sample_radius C₁ m₁ D₁ len head hDegree hD
  have root := point_bound_at L (sourceRadius C₁) one (var 0) bounds
    (lt_congr (.eqRefl _) (samples_length C₁ m₁ D₁).eqSymm hi)
  exact .andI root (sample_residual C₁ m₁ _ D₁ (var 0) len hD hi root
    (GaussianExactMonicSampleBounds.samples_coefficient_error C₁ m₁ D₁ len head hDegree hD))

def stageValueCaps (F G P Q m U V K t : PTm n) : Fm PTm n :=
  let C := polynomial F m
  let L := samples C m (stageDenominator F G P Q m U V K t)
  factorsBounded listBody m (sampledValues G m L) (U*unit t+K*V) (V*unit t)

def cofinalValueCaps (F G P Q m U V K : PTm n) : Fm PTm n := .all
  (stageValueCaps (Syn.shift F) (Syn.shift G) (Syn.shift P) (Syn.shift Q) (Syn.shift m)
    (Syn.shift U) (Syn.shift V) (Syn.shift K) (var 0))

ipra_subst stageValueCaps [subst_factorsBounded]
ipra_subst cofinalValueCaps [Syn.subst_shift, Syn.shift_subst]

private theorem stage_value_caps_at (F G P Q m U V K t : PTm n)
    (h : Γ ⊢[PRAAx] cofinalValueCaps F G P Q m U V K) :
    Γ ⊢[PRAAx] stageValueCaps F G P Q m U V K t := by
  simpa only [cofinalValueCaps, subst_stageValueCaps, Syn.subst_inst_shift, Syn.inst_zero, Syn.subst_var]
    using h.allE t

private theorem norm_slack_at_exact_samples (F G P Q m U V K t : PTm n)
    (h : Γ ⊢[PRAAx] input F G m zero zero) (hV : Γ ⊢[PRAAx] le one V)
    (bezout : Γ ⊢[PRAAx] bezoutIdentity (polynomial F m) P Q)
    (caps : Γ ⊢[PRAAx] stageValueCaps F G P Q m U V K t) :
    Γ ⊢[PRAAx] slack (embed (norm F G m)) (pw U m) (pw V m) (one+productSlack U V K m) t := by
  let C := polynomial F m
  let R := sourceRadius C
  let A := residualNumerator F m
  let J := pairGap F Q m
  let D := stageDenominator F G P Q m U V K t
  let L := samples C m D
  have paid := stage_payments (Γ := Γ) F G P Q m U V K t
  have len := monic_length (Γ := Γ) (coefficientRows F m) m (embed scalarZero)
  have head := monic_head (Γ := Γ) (coefficientRows F m) m (embed scalarZero)
  have sep := exact_sample_separation C P Q m D len head h.andE₁ paid.andE₁ bezout paid.andE₂.andE₁
  exact norm_slack_of_approximate_values F G m L R A D U V J K one t
    h (samples_length C m D) (radius_positive _) paid.andE₁ hV (pair_gap_positive F Q m)
    (actual_root_rows F m D h.andE₁ paid.andE₁) sep caps paid.andE₂.andE₂

/-- The cofactors and the original scalar evaluation bound suffice for the exact
root product at the original matrix clocks. The root list, separation and
determinant error schedules all use the same computed exact-polynomial sample. -/
theorem root_product_bound_of_exact_samples (F G P Q m U V K : PTm n)
    (h : Γ ⊢[PRAAx] input F G m zero zero) (hV : Γ ⊢[PRAAx] le one V)
    (bezout : Γ ⊢[PRAAx] bezoutIdentity (polynomial F m) P Q)
    (caps : Γ ⊢[PRAAx] cofinalValueCaps F G P Q m U V K) :
    Γ ⊢[PRAAx] rootProductBounds (embeddedMatrix F G m) m (pw U m) (pw V m) one := by
  apply root_product_bounds_of_determinant _ _ _ _ h.andE₁ (pw_one_le hV m)
  apply GaussianRationalReciprocal.bound_congr (norm_embedding F G m) (.eqRefl _) (.eqRefl _)
  apply slack_removal _ _ _ (one+productSlack U V K m) (pw_one_le hV m)
  unfold GaussianRationalSlackRemoval.allSlack
  ipra_enter with [h, hV, bezout, caps]
    using [subst_input, subst_bezoutIdentity, subst_polynomial, subst_cofinalValueCaps, subst_norm,
      subst_embed, subst_productSlack, GaussianRationalSlackRemoval.subst_slack]
  let sh := fun t : PTm n => Syn.shift t
  have now := stage_value_caps_at (sh F) (sh G) (sh P) (sh Q) (sh m) (sh U) (sh V) (sh K) (var 0) caps
  exact norm_slack_at_exact_samples (sh F) (sh G) (sh P) (sh Q) (sh m) (sh U) (sh V) (sh K) (var 0)
    h hV bezout now

end LeanProofs.IPRA.Analysis.RationalMonicExactEmbeddingCap
