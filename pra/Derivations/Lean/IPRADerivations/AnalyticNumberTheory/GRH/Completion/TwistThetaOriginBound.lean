import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaTailIntegrand
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPhaseTransfer
import IPRADerivations.Analysis.Polynomials.RootFinding.DominantTerms.DirectionSelection.GaussianDominantPairAlgebra
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.LogicTactics

/-! An inverse-time bound for the finite theta sums at small times.
The unit bound on the first rows and the reciprocal-square bound on the
remaining rows give a constant bound after multiplying by time. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOriginBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalDistanceOrder (distance_radius_mono norm_from_distance_same)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one_right)
open GaussianRationalRiemannRefinement (termsDistance)
open GeneratedExponentTables (count)
open QSumTactics (qsum_bounded)
open RetainedCharacterDyadicRadius (phaseClock)
open TwistThetaAmplitudes (unitAmplitudes amplitude_at subst_unitAmplitudes)
open TwistThetaCandidateReadback (prime_body_at)
open TwistThetaCharacterAmplitudes (characterBody mobiusCharacterBody rawCharacterBody rawMobiusCharacterBody)
open TwistThetaCoefficientPhaseTransfer (nativeData rowError selected_phase_terms)
open TwistThetaOriginalCoefficients (originalBody originalData original_weight_bound subst_originalData)
open TwistThetaOriginalTruncation (thetaSum character_unit cutoff_distance)
open TwistThetaPhaseTransfer (theta_phase_transfer_at_time)
open TwistThetaRetainedPrimitiveData (data thetaParity theta_parity_le_one selected_amplitudes)
open TwistThetaTailIntegrand (theta_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem unit_prefix (f : PTm 2) (M N d U V j p x z : PTm n)
    (hMN : Γ ⊢[PRAAx] le M N) (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N x) :
    Γ ⊢[PRAAx] bounded (thetaSum f M d U V j p x z) M one := by
  unfold thetaSum
  refine bound_congr (.eqRefl _) (Common.mul_one_right M) (.eqRefl _)
    (qsum_bounded _ M _ one one (le_refl one) ?_)
  ipra_enter [hi] with [hMN, hV, hj, coef] using [subst_originalData, subst_unitAmplitudes]
  ipra_scope i sh _
  have amplitude := amplitude_at f (sh N) (sh x) i coef (lt_of_lt_of_le hi hMN)
  ipra_rcases original_weight_bound f i (sh U) (sh V) (sh j) (sh p) (sh x) (sh z) hV hj amplitude
    as ⟨hD, unitBound, _, row⟩
  have unit := bounded_radius_mono _ _ _ one one hD (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm unitBound) row
  exact bound_congr (prime_body_at (originalBody f) (sh d)
    (originalData (sh U) (sh V) (sh j) (sh p) (sh x) (sh z)) i).eqSymm
    (one_mul one) (.eqRefl _) (bounded_product_one_right (le_refl one) unit (character_unit (sh d) (succ i)))

private theorem bound_at_small_time (f : PTm 2) (N d U V j p x z : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V) (hUV : Γ ⊢[PRAAx] le U V)
    (hj : Γ ⊢[PRAAx] le j one) (coef : Γ ⊢[PRAAx] unitAmplitudes f N x) :
    Γ ⊢[PRAAx] bounded (thetaSum f N d U V j p x z) (num 3*V) U := by
  let Q := quo V U
  let K := succ Q
  have hK : Γ ⊢[PRAAx] le one K := Common.one_le_succ _
  have hUp := Common.pos_of_one_le hU
  have lower : Γ ⊢[PRAAx] le V (U*K) := le_of_lt (Division.lt_mul_succ_quo hUp)
  have upper : Γ ⊢[PRAAx] le (U*K) (two*V) :=
    le_congr (mul_succ U Q).eqSymm (by ipra_ring)
      (Common.add_le_add (Division.mul_quo_le hUp) hUV)
  ipra_cases (le_total N K) as [hNK, hKN] with [hU, hV, hj, coef, hK, lower, upper]
  · have cap := le_trans (mul_le_mul_left U hNK) upper
    exact bounded_radius_mono _ _ _ _ _ (le_refl one) hU (by ipra_le! with [cap])
      (unit_prefix f N N d U V j p x z (le_refl N) hV hj coef)
  · let L := monus N K
    let Δ := le K N :: Γ
    have split : Δ ⊢[PRAAx] N ≐ K+L := eq_add_of_le hKN
    have long : Δ ⊢[PRAAx] unitAmplitudes f (K+L) x := by
      ipra_eqSubst (unitAmplitudes f (var 0) (Syn.shift x)) using split, coef [subst_unitAmplitudes]
    have near := cutoff_distance f K L d U V j p x z hK hU hV hj long
    have tailDen : Δ ⊢[PRAAx] le one (U*U*K) := by ipra_pos with [hK, hU]
    have pay : Δ ⊢[PRAAx] le ((V*V)*U) (V*(U*U*K)) :=
      le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (V*U) lower)
    have tail := distance_radius_mono _ _ _ _ V U tailDen hU pay near
    have front := bounded_radius_mono _ _ _ (two*V) U (le_refl one) hU
      (le_congr (mul_comm U K) (Common.mul_one_right _).eqSymm upper)
      (unit_prefix f K N d U V j p x z hKN hV hj coef)
    have read : Δ ⊢[PRAAx] thetaSum f (K+L) d U V j p x z ≐ thetaSum f N d U V j p x z := by
      ipra_congr! with [split.eqSymm]
    exact bound_congr read (by ipra_ring) (.eqRefl _) (norm_from_distance_same hU tail front)

/-- At every positive rational time, the original finite theta sum of
unit-bounded coefficients has norm at most three divided by time. -/
theorem theta_origin_bound (f : PTm 2) (N d U V j p x z : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hj : Γ ⊢[PRAAx] le j one) (coef : Γ ⊢[PRAAx] unitAmplitudes f N x) :
    Γ ⊢[PRAAx] bounded (thetaSum f N d U V j p x z) (num 3*V) U := by
  ipra_cases (le_total U V) as [hUV, hVU] with [hN, hU, hV, hj, coef]
  · exact bound_at_small_time f N d U V j p x z hU hV hUV hj coef
  · have cap := theta_bound f N d U V j p x z hN hU hV hj coef
    have hD : le V U :: Γ ⊢[PRAAx] le one (U*U) := by ipra_pos with [hU]
    have pay := mul_le_mul_right (two*V*U) hVU
    exact bounded_radius_mono _ _ _ _ _ hD hU (by ipra_le! with [pay]) cap


/-- The inverse-time bound transfers to later coefficients when their
error is paid at the common time denominator. -/
theorem theta_origin_bound_of_phase (f g : PTm 2) (N d U V j p x y z C D : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hD : Γ ⊢[PRAAx] le one D) (hj : Γ ⊢[PRAAx] le j one)
    (clock : Γ ⊢[PRAAx] le (two*V*C) D) (coef : Γ ⊢[PRAAx] unitAmplitudes g N y)
    (phase : Γ ⊢[PRAAx] termsDistance f g N x y C D) :
    Γ ⊢[PRAAx] bounded (thetaSum f N d U V j p x z) (num 4*V) U := by
  have near := theta_phase_transfer_at_time f g N d U V j p x y z C D hN hU hV hD hj phase
  have hUD : Γ ⊢[PRAAx] le one (U*U*D) := by ipra_pos with [hU, hD]
  have clock' : Γ ⊢[PRAAx] le (two*V*C) (U*D) :=
    le_trans clock (le_congr (one_mul D) (.eqRefl _) (mul_le_mul_right D hU))
  have pay : Γ ⊢[PRAAx] le ((two*((V*V)*C))*U) (V*(U*U*D)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (V*U) clock')
  have close := distance_radius_mono _ _ _ _ V U hUD hU pay near
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (norm_from_distance_same hU close (theta_origin_bound g N d U V j p y z hN hU hV hj coef))

/-- Both native theta series, including the Möbius coefficients, obey
the bound at every positive time on the common denominator. -/
theorem selected_native_origin_bound (Q o c s N d U V p z : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (late : Γ ⊢[PRAAx] le (phaseClock (succ s)) c) (hN : Γ ⊢[PRAAx] le one N)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (clock : Γ ⊢[PRAAx] le (two*V*rowError) (unit s)) :
    let x := nativeData Q o c s
    let j := thetaParity Q o
    Γ ⊢[PRAAx] bounded (thetaSum rawCharacterBody N d U V j p x z) (num 4*V) U ⋏
      bounded (thetaSum rawMobiusCharacterBody N d U V j p x z) (num 4*V) U := by
  intro x j
  let y := data Q o s
  have hj := theta_parity_le_one (Γ := Γ) Q o
  ipra_rcases (selected_amplitudes Q o s N hQ ho) as ⟨coef, mobiusCoef⟩
  ipra_rcases (selected_phase_terms Q o c s N hQ ho late) as ⟨phase, mobiusPhase⟩
  ipra_split
  · exact theta_origin_bound_of_phase rawCharacterBody characterBody N d U V j p x y z rowError (unit s)
      hN hU hV (unit_positive s) hj clock coef phase
  · exact theta_origin_bound_of_phase rawMobiusCharacterBody mobiusCharacterBody N d U V j p x y z rowError (unit s)
      hN hU hV (unit_positive s) hj clock mobiusCoef mobiusPhase

/-- The right-edge real time factor cancels the inverse-time envelope.
A unit Gaussian phase can carry the imaginary exponent. -/
theorem right_weight_bound (v phase U V C : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (value : Γ ⊢[PRAAx] bounded v (C*V) U) (phaseUnit : Γ ⊢[PRAAx] bounded phase one one) :
    Γ ⊢[PRAAx] bounded (qmul (qmul v (radiusPoint U V)) phase) C one := by
  let w := radiusPoint U V
  have prod := bounded_product v w (C*V) U U V hU hV value (radius_bounded U V hV)
  have den : Γ ⊢[PRAAx] le one (U*V) := by ipra_pos with [hU, hV]
  have pay : Γ ⊢[PRAAx] le (((C*V)*U)*one) (C*(U*V)) := by ipra_le!
  have atTime := bounded_radius_mono _ _ _ _ _ den (le_refl one) pay prod
  exact bound_congr (.eqRefl _) (Common.mul_one_right C) (.eqRefl _)
    (bounded_product_one_right (le_refl one) atTime phaseUnit)

#print axioms theta_origin_bound
#print axioms selected_native_origin_bound
#print axioms right_weight_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOriginBound
