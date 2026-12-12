import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossEmbeddings
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossLower

/-! Nonvanishing of the actual norm from the same monic solver
table used for the upper estimate. Separation is derived from the
cofactors and the chosen clock. The reciprocal cost of the
Vandermonde matrix is paid before comparing the two products. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianExactMonicSampleBounds (samples samples_length radius_positive)
open GaussianExactMonicSampleSeparation (bezoutIdentity sourceRadius exact_sample_separation)
open GaussianPolynomialMonicCompanion (monic_length monic_head)
open GaussianPolynomialMonicNorm (input)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteLowerProduct (factorsLower uniform_product_lower)
open GaussianRationalFiniteProduct (qprod)
open GaussianRationalFiniteUpperProduct (factorsBounded)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalVariableHornerBudget (denominator_positive)
open GaussianScalarListedDiagonal (listBody)
open GaussianVandermondeSeparationReciprocal (reciprocal_of_separated_roots)
open RationalGaussianEmbedding (embed scalarZero)
open RationalMonicEmbeddingDiagonal (sampledValues)
open RationalMonicEmbeddingNormResidual (norm_against_sampled_embedding_product)
open RationalMonicEmbeddingProductCaps (all_product_caps)
open RationalMonicEmbeddingSlackStage (fixed_integer_cap)
open RationalMonicExactEmbeddingCap (polynomial pairGap residualNumerator stageDenominator
  stageValueCaps stage_payments pair_gap_positive actual_root_rows)
open RationalMonicScalarNorm (norm norm_embedding)
open RationalMonicVandermondeResidual (coefficientRows)
open TerminalCompletionExponential (completionExponent)
open TerminalCrossEmbeddings (observations estimated paid)
open TerminalCrossLower (floors persist)
open TerminalCrossProduct (conditions)

namespace TerminalCrossSamples

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem distance (F G P Q m U V K t : PTm n)
    (h : Γ ⊢[PRAAx] input F G m zero zero) (hV : Γ ⊢[PRAAx] le one V)
    (bezout : Γ ⊢[PRAAx] bezoutIdentity (polynomial F m) P Q)
    (caps : Γ ⊢[PRAAx] stageValueCaps F G P Q m U V K t) :
    let L := samples (polynomial F m) m (stageDenominator F G P Q m U V K t)
    Γ ⊢[PRAAx] distanceBounded (embed (norm F G m)) (qprod listBody m (sampledValues G m L))
      one (unit t) := by
  intro L
  let C := polynomial F m
  let D := stageDenominator F G P Q m U V K t
  let R := sourceRadius C
  let A := residualNumerator F m
  let J := pairGap F Q m
  have pay := stage_payments (Γ := Γ) F G P Q m U V K t
  have len := monic_length (Γ := Γ) (coefficientRows F m) m (embed scalarZero)
  have head := monic_head (Γ := Γ) (coefficientRows F m) m (embed scalarZero)
  have sep := exact_sample_separation C P Q m D len head h.andE₁ pay.andE₁ bezout pay.andE₂.andE₁
  have size := samples_length (Γ := Γ) C m D
  have inv := reciprocal_of_separated_roots L m J size (pair_gap_positive F Q m) sep
  have rows := actual_root_rows F m D h.andE₁ pay.andE₁
  have fixed := fixed_integer_cap (sampledValues G m L) m U V K t hV caps
  have matrices := all_product_caps F G m L R A D (U+K*V) one h size (radius_positive _)
    pay.andE₁ (le_refl _) rows fixed
  have near := norm_against_sampled_embedding_product F G m L R A D _ _ h size
    (radius_positive _) pay.andE₁ rows inv matrices.andE₁ matrices.andE₂
  exact distance_radius_mono _ _ _ _ _ _ (Common.one_le_mul _ _ pay.andE₁ (denominator_positive _))
    (unit_positive _) pay.andE₂.andE₂ near

theorem product_lower (T c b N k m Y B t K : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] le (K*B) (unit t))
    (near : Γ ⊢[PRAAx] observations T c b N k m Y t K)
    (low : Γ ⊢[PRAAx] floors T c b N k m B) :
    Γ ⊢[PRAAx] lower (qprod listBody m Y) one (pw B m) := by
  refine uniform_product_lower listBody m Y B hB ?_
  unfold factorsLower
  ipra_enter [hi] with [hB,h] using [subst_unit]
  ipra_scope i sh Δ shifting [B,t,K]
  have paid : Δ ⊢[PRAAx] le (K'*B') (one*unit t') :=
    le_congr (.eqRefl _) (one_mul _).eqSymm h
  exact persist _ _ _ _ hB (le_refl _)
    (distance_radius_mono _ _ _ _ _ _ (unit_positive _) hB paid (near.allOpen.wk.impE hi))
    (low.allOpen.wk.impE hi)

end TerminalCrossSamples

namespace TerminalOrbitCeiling.Data

variable {Γ : List (Fm PTm 1)} (z : Data)

theorem nonzero_of_embeddings (P Q B K T c b N k r : PTm 1) (a e : ZT 1)
    (shape : Γ ⊢[PRAAx] input z.F z.G z.degree zero zero)
    (bezout : Γ ⊢[PRAAx] bezoutIdentity (polynomial z.F z.degree) P Q)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c)
    (hr : Γ ⊢[PRAAx] le r k) (hD : Γ ⊢[PRAAx] le one z.denominator)
    (hv : Γ ⊢[PRAAx] zle (completionExponent k r a e) z.exponent)
    (h : Γ ⊢[PRAAx] conditions T c b N k r z.denominator z.degree a e)
    (near : Γ ⊢[PRAAx] z.comparisons P Q B K T c b N k)
    (hB : Γ ⊢[PRAAx] le one B) (low : Γ ⊢[PRAAx] floors T c b N k z.degree B) :
    Γ ⊢[PRAAx] z.nonzero := by
  have hp := z.positive hD
  have caps := estimated T c b N k r z.denominator z.clock z.degree _ (z.sampleClock B K) K
    a e z.exponent hb hc hr hD hp hv h near
  have close := TerminalCrossSamples.distance z.F z.G P Q z.degree z.top z.bottom K (z.sampleClock B K)
    shape hp bezout caps
  have room := paid (Γ := Γ) z.F z.G z.degree z.top z.bottom B K
  have lower := TerminalCrossSamples.product_lower T c b N k z.degree _ B (z.sampleClock B K) K hB
    (le_trans (le_add_right _ _) room) near low
  exact z.nonzero_at _ _ _ (pw_one_le hB z.degree) (le_trans (le_add_left _ _) room)
    (distance_congr (norm_embedding z.F z.G z.degree) (.eqRefl _) (.eqRefl _) (.eqRefl _) close) lower

#print axioms TerminalCrossSamples.distance
#print axioms TerminalCrossSamples.product_lower
#print axioms nonzero_of_embeddings

end TerminalOrbitCeiling.Data

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
