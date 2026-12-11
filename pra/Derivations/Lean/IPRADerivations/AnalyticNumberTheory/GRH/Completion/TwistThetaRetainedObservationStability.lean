import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryObservationStability

/-! Transfer a fixed retained detector observation to a later native
one. The detector precision depends only on the compact time window
and the desired error, independently of all extended prefix lengths. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedObservationStability

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono subst_unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same
  norm_from_distance_same)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalRiemannRefinement (termsDistance subst_termsDistance term_distance_at)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open RationalGaussianEmbedding (embed)
open RetainedCharacterDyadicRadius (phaseClock)
open RetainedPrimitivePacket (conductor primitiveOrdinal)
open TwistThetaCharacterAmplitudes (characterBody rawCharacterBody raw_character_at)
open TwistThetaCoefficientPhaseTransfer (nativeData rowError selected_phase_terms subst_nativeData subst_data subst_rowError)
open TwistThetaCompactPoissonTruncation (weighted_square_distance)
open TwistThetaOrdinaryObservationStability (cutoff precision clock weighted_stability_of_units)
open TwistThetaOriginBound (theta_origin_bound)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaPhaseTransfer (theta_phase_transfer)
open TwistThetaRetainedPrimitiveData (data thetaParity theta_parity_le_one selected_amplitudes)
open TwistThetaWeightedNormVariation (weightedNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Native rows use only the raw phase clock c. Their auxiliary
observation index s need not agree with the detector precision s₀. -/
private theorem independent_rows (Q o c s s₀ F : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (late : Γ ⊢[PRAAx] le (phaseClock (succ s₀)) c) :
    Γ ⊢[PRAAx] termsDistance rawCharacterBody characterBody F (nativeData Q o c s) (data Q o s₀)
      rowError (unit s₀) := by
  have near := (selected_phase_terms Q o c s₀ F hQ ho late).andE₁
  unfold termsDistance
  ipra_enter [hi] with [near] using [subst_termsDistance, subst_nativeData, subst_data, subst_rowError, subst_unit]
  ipra_scope i sh Δ shifting [Q, o, c, s, s₀, F]
  let m := conductor Q' o'
  let b := primitiveOrdinal Q' o'
  have read := (raw_character_at (Γ := Δ) m b c' s₀' i).eqTrans (raw_character_at m b c' s' i).eqSymm
  exact distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (term_distance_at _ _ F' _ _ _ _ i near hi)

/-- A common detector precision pays both the raw theta perturbation
and the corresponding perturbation of its weighted squared norm. -/
def phaseBits (M E : PTm n) : PTm n :=
  let C := two*(M*M)*rowError
  let A := num 3*M
  binaryLength (C+num 16*((A+(one+A))*C)*E)

ipra_subst phaseBits [GaussianRootSchedule.subst_binaryLength, subst_rowError, two, one]

theorem weighted_phase (Q o c s s₀ F d U V M E q z : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hF : Γ ⊢[PRAAx] le one F) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hE : Γ ⊢[PRAAx] le one E)
    (ratio : Γ ⊢[PRAAx] le V (M*U)) (time : Γ ⊢[PRAAx] le U (num 16*V))
    (bits : Γ ⊢[PRAAx] le (phaseBits M E) s₀) (late : Γ ⊢[PRAAx] le (phaseClock (succ s₀)) c) :
    let j := thetaParity Q o
    let fixed := thetaSum characterBody F d U V j q (data Q o s₀) z
    let raw := thetaSum rawCharacterBody F d U V j q (nativeData Q o c s) z
    Γ ⊢[PRAAx] bounded raw (one+num 3*M) one ⋏
      distanceBounded (embed (weightedNorm fixed U V)) (embed (weightedNorm raw U V)) one E := by
  intro j fixed raw
  let C := two*(M*M)*rowError
  let A := num 3*M
  let D := unit s₀
  have hD : Γ ⊢[PRAAx] le one D := unit_positive s₀
  have budget : Γ ⊢[PRAAx] le (C+num 16*((A+(one+A))*C)*E) D :=
    le_trans (binary_length_correct _).andE₁ (unit_monotone bits)
  have hj := theta_parity_le_one (Γ := Γ) Q o
  have rows := independent_rows Q o c s s₀ F hQ ho late
  have near := theta_phase_transfer rawCharacterBody characterBody F d U V M j q (nativeData Q o c s)
    (data Q o s₀) z rowError D hF hV hD ratio hj rows
  have cap : Γ ⊢[PRAAx] bounded fixed A one :=
    bounded_radius_mono _ _ _ _ _ hU (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (mul_assoc _ _ _).eqSymm (mul_le_mul_left (num 3) ratio))
      (theta_origin_bound characterBody F d U V j q (data Q o s₀) z hF hU hV hj
        (selected_amplitudes Q o s₀ F hQ ho).andE₁)
  have small := distance_radius_mono _ _ _ _ one one hD (le_refl one)
    (le_congr (Common.mul_one_right C).eqSymm (one_mul D).eqSymm (le_trans (le_add_right _ _) budget)) near
  have native := norm_from_distance_same (le_refl one) small cap
  have step := weighted_square_distance fixed raw U V (num 16) A (one+A) C D hV hD time cap native
    (distance_symmetric _ _ _ _ hD near)
  refine .andI native ?_
  exact distance_radius_mono _ _ _ _ _ _ hD hE
    (le_congr (.eqRefl _) (one_mul D).eqSymm (le_trans (le_add_left _ _) budget)) step

/-- Fix the stored prefix, Gaussian clock and detector precision before
choosing F, q and c. The native and stored observations may then be
compared at either parity of the inducing character. -/
theorem weighted_control (Q o c s s₀ N F d U V M E p q z : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hM : Γ ⊢[PRAAx] le one M) (hE : Γ ⊢[PRAAx] le one E)
    (ratio : Γ ⊢[PRAAx] le V (M*U)) (time : Γ ⊢[PRAAx] le U (num 16*V))
    (cut : Γ ⊢[PRAAx] le (cutoff M (two*E)) N) (paid : Γ ⊢[PRAAx] le (clock M (two*E) N) p)
    (bits : Γ ⊢[PRAAx] le (phaseBits M (two*E)) s₀)
    (extend : Γ ⊢[PRAAx] le N F) (advance : Γ ⊢[PRAAx] le p q)
    (late : Γ ⊢[PRAAx] le (phaseClock (succ s₀)) c) :
    let j := thetaParity Q o
    let fixed := thetaSum characterBody N d U V j p (data Q o s₀) z
    let raw := thetaSum rawCharacterBody F d U V j q (nativeData Q o c s) z
    Γ ⊢[PRAAx] bounded raw (one+num 3*M) one ⋏
      distanceBounded (embed (weightedNorm fixed U V)) (embed (weightedNorm raw U V)) one E := by
  intro j fixed raw
  have hD : Γ ⊢[PRAAx] le one (two*E) := by ipra_pos with [hE]
  have hF : Γ ⊢[PRAAx] le one F :=
    le_trans (by ipra_pos with [hM, hD] using [cutoff, precision]) (le_trans cut extend)
  have stored := weighted_stability_of_units characterBody N F d U V M (two*E) p q j (data Q o s₀) z
    hU hV hM hD ratio time cut paid (theta_parity_le_one Q o) extend
    (selected_amplitudes Q o s₀ F hQ ho).andE₁ advance
  have native := weighted_phase Q o c s s₀ F d U V M (two*E) q z hQ ho hF hU hV hD ratio time bits late
  refine .andI native.andE₁ ?_
  exact distance_radius_mono _ _ _ _ _ _ hD hE (by ipra_le!)
    (distance_triangle_same _ _ _ _ _ _ hD stored native.andE₂)

theorem weighted_stability (Q o c s s₀ N F d U V M E p q z : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hM : Γ ⊢[PRAAx] le one M) (hE : Γ ⊢[PRAAx] le one E)
    (ratio : Γ ⊢[PRAAx] le V (M*U)) (time : Γ ⊢[PRAAx] le U (num 16*V))
    (cut : Γ ⊢[PRAAx] le (cutoff M (two*E)) N) (paid : Γ ⊢[PRAAx] le (clock M (two*E) N) p)
    (bits : Γ ⊢[PRAAx] le (phaseBits M (two*E)) s₀)
    (extend : Γ ⊢[PRAAx] le N F) (advance : Γ ⊢[PRAAx] le p q)
    (late : Γ ⊢[PRAAx] le (phaseClock (succ s₀)) c) :
    let j := thetaParity Q o
    let fixed := thetaSum characterBody N d U V j p (data Q o s₀) z
    let raw := thetaSum rawCharacterBody F d U V j q (nativeData Q o c s) z
    Γ ⊢[PRAAx] distanceBounded (embed (weightedNorm fixed U V)) (embed (weightedNorm raw U V)) one E :=
  (weighted_control Q o c s s₀ N F d U V M E p q z hQ ho hU hV hM hE ratio time cut paid bits
    extend advance late).andE₂

#print axioms weighted_phase
#print axioms weighted_control
#print axioms weighted_stability

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedObservationStability
