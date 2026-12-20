import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalDetectorRows
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveAxisBound
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianScalarOrderCut

/-! The positive scalar segment cap bounds the identical Gaussian
fold used in the reciprocal quadrature comparison. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorNormSegmentBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianPositiveAxisBound (bounded_iff_scalar_le)
open GaussianPositiveRealArithmetic (positive_embed)
open GaussianRationalHorner (qmul)
open GaussianRationalL1 (nonnegative_of_lower)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticBounds (natCode natCode_nonnegative add_monotone)
open GaussianScalarOrderCut (scalar_nonnegative)
open RationalArgmin (rationalLE rationalLE_congr eq_le transitive)
open RationalArithmetic (add recode)
open RationalConvexSecants (nonnegative)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalGaussianEmbedding (embed embed_canonical embed_recode scalarZero rational_equal_of_embed subst_embed)
open RationalGaussianRealPart (embedBody)
open RationalNonnegativeFiniteSums (sum_nonnegative product_nonnegative)
open RationalReciprocalPowerTail (add_zero_right)
open TwistThetaDetectorGrid (panelCount)
open TwistThetaDetectorNormSegment (body packet integral integral_le gaussian_integral_readback)
open GaussianWeightedNormRoots (lower bracket)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaReciprocalDetectorRows (sample fine_at subst_packet)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem segment_positive (f : PTm 2) (N prime K T R j p x z H a L : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le one H)
    (hM : Γ ⊢[PRAAx] le one ((T*K)*R)) : Γ ⊢[PRAAx] nonnegative (integral f N prime K T R j p x z H a L) := by
  apply product_nonnegative _ _ (scalar_nonnegative _ one _ hM (fraction_represents one _ hM))
  apply sum_nonnegative
  unfold nonnegativeRows
  ipra_enter [_hi] with [hK, hR, hH] using [subst_packet]
  let sh (u : PTm n) := Syn.shift u
  let Δ := lt (var 0) (sh L) :: Γ.map Fm.shift
  let U := (sh K*sh R)+(sh a+var 0)
  let V := (sh T*sh K)*sh R
  let v := thetaSum f (sh N) (succ (sh prime)) U V (sh j) (sh p) (sh x) (sh z)
  let r := lower v V U (sh H)
  let e := fraction two (sh H)
  let s := inst2 (body f) (var 0)
    (packet (sh N) (sh prime) (sh K) (sh T) (sh R) (sh j) (sh p) (sh x) (sh z) (sh H) (sh a))
  let Z := natCode (zero : PTm (n+1))
  have hU : Δ ⊢[PRAAx] le one U :=
    le_trans (GaussianRationalHorner.positive_product _ _ hK hR) (le_add_right (sh K*sh R) _)
  have root := (bracket v V U (sh H) hU hH).andE₁
  have pad := scalar_nonnegative e two (sh H) hH (fraction_represents _ _ hH)
  have zeroRead : Δ ⊢[PRAAx] add Z Z ≐ Z :=
    add_zero_right Z (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
  have nonnegative : Δ ⊢[PRAAx] nonnegative (add r e) :=
    rationalLE_congr zeroRead (.eqRefl _) (add_monotone _ _ _ _ root pad)
  have read : Δ ⊢[PRAAx] embed s ≐ embed (add r e) := by
    simpa only [s, embedBody, inst2, subst_embed, sample, U, V, v, r, e]
      using fine_at (Γ := Δ) f (sh N) (sh prime) (sh K) (sh T) (sh R) (sh j) (sh p)
        (sh x) (sh z) (sh H) (sh a) (var 0)
  exact transitive nonnegative (eq_le (rational_equal_of_embed (add r e) s read.eqSymm))

/-- Pass the paid scalar detector cap to the exact fine Gaussian
quadrature body and payload used by the reciprocal partition. -/
theorem bounded_segment (f : PTm 2) (N prime K T R j p x z H a L C D : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T) (hR : Γ ⊢[PRAAx] le one R)
    (hH : Γ ⊢[PRAAx] le one H) (hD : Γ ⊢[PRAAx] le one D)
    (inside : Γ ⊢[PRAAx] le (a+L) (R*panelCount K T))
    (cap : Γ ⊢[PRAAx] rationalLE
      (add (TwistThetaRefinedGridQuadrature.refinedGrid f N prime K T R j p x z H) (fraction (num 32) H))
      (fraction C D)) :
    Γ ⊢[PRAAx] bounded (qmul (GaussianPositiveRationalLogarithm.fraction one ((T*K)*R))
      (GaussianRationalFiniteSum.sum (embedBody (body f)) L (packet N prime K T R j p x z H a))) C D := by
  let v := integral f N prime K T R j p x z H a L
  have hM : Γ ⊢[PRAAx] le one ((T*K)*R) := by ipra_pos with [hT, hK, hR]
  have nonnegative := segment_positive f N prime K T R j p x z H a L hK hR hH hM
  have positive := positive_embed v (nonnegative_of_lower (natCode zero) v (natCode_nonnegative zero) nonnegative)
  have raw := transitive (integral_le f N prime K T R j p x z H a L hK hT hR hH inside) cap
  have component : Γ ⊢[PRAAx] rationalLE (fstT (embed v)) (fraction C D) :=
    rationalLE_congr (fst_pair (recode v) scalarZero).eqSymm (.eqRefl _)
      (transitive (eq_le (rational_equal_of_embed (recode v) v (embed_recode v))) raw)
  have bound := (bounded_iff_scalar_le (embed v) C D (embed_canonical v) positive hD).iffMpr component
  exact bound_congr (gaussian_integral_readback f N prime K T R j p x z H a L hM).eqSymm (.eqRefl _) (.eqRefl _) bound

#print axioms bounded_segment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorNormSegmentBound
