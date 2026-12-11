import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCoefficientPhaseTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPanelVariation
import IPRADerivations.Analysis.Series.ReciprocalSquares.GaussianReciprocalSquarePrefixBound

/-! The original inverse-square Gaussian envelope carries a phase-clock
error through every finite theta cutoff with a uniform cost. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPhaseTransfer

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianPolynomialDeterminantTerms (one_mul_canonical)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (qmul qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (qone qone_bounded bound_congr subst_qone)
open GaussianRationalRiemannRefinement (termsDistance subst_termsDistance term_distance_at)
open GaussianRationalRoundedPower (distance_mul_left multiply_distance_bound)
open GaussianInverseBinomialRows (pairAddBody)
open GaussianRationalMatrixFiniteSums (negativeBody)
open GeneratedExponentTables (count)
open QSumTactics (qsum_compile_sub qsum_read_sub)
open RetainedBoundedSquareSummation (squareRows prefix_bound)
open RetainedCharacterDyadicRadius (phaseClock)
open TwistThetaCandidateReadback (primeThetaBody primeCharacter)
open TwistThetaCharacterAmplitudes (characterBody mobiusCharacterBody rawCharacterBody rawMobiusCharacterBody)
open TwistThetaCoefficientPhaseTransfer (rowError nativeData selected_phase_terms)
open TwistThetaGaussianParityVariation (sample)
open TwistThetaOriginalCoefficients (originalBody originalData originalTerm original_body_at original_weight_bound subst_originalData)
open TwistThetaOriginalTruncation (thetaSum character_unit)
open TwistThetaPanelVariation (prime_sample_at)
open TwistThetaRetainedPrimitiveData (data thetaParity theta_parity_le_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem gaussian_inverse_square (i U V j p z : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one) :
    Γ ⊢[PRAAx] bounded (sample (succ i*U) V j z p) (V*V) (U*U*(succ i*succ i)) := by
  let f : PTm 2 := qone
  let a := succ i*U
  let w := sample a V j z p
  have unit : Γ ⊢[PRAAx] bounded (inst2 f i zero) one one := by
    simpa only [f, inst2, subst_qone] using (qone_bounded (Γ := Γ))
  ipra_rcases (original_weight_bound f i U V j p zero z hV hj unit) as ⟨hD, _unit, inverse, boundedRow⟩
  have readTerm : Γ ⊢[PRAAx] originalTerm f i U V j p zero z ≐ w := by
    change Γ ⊢[PRAAx] qmul (inst2 f i zero) w ≐ w
    simp only [f, inst2, subst_qone]
    exact one_mul_canonical w (qmul_canonical _ _)
  have read := (original_body_at f i U V j p zero z).eqTrans readTerm
  have denom : Γ ⊢[PRAAx] le one (U*U*(succ i*succ i)) := by ipra_pos with [hU]
  exact bound_congr read (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ hD denom (le_congr (by ipra_ring) (.eqRefl _) inverse) boundedRow)

private theorem phase_row_distance (f g : PTm 2) (i r U V j p x y z C D : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V) (hD : Γ ⊢[PRAAx] le one D)
    (hj : Γ ⊢[PRAAx] le j one) (near : Γ ⊢[PRAAx] distanceBounded (inst2 f i x) (inst2 g i y) C D) :
    Γ ⊢[PRAAx] distanceBounded
      (inst2 (primeThetaBody (originalBody f)) i (pairT r (originalData U V j p x z)))
      (inst2 (primeThetaBody (originalBody g)) i (pairT r (originalData U V j p y z)))
      ((V*V)*C) ((U*U)*D*(succ i*succ i)) := by
  let a := succ i
  let c := primeCharacter r a
  let w := sample (a*U) V j z p
  have den : Γ ⊢[PRAAx] le one (U*U*(a*a)) := by ipra_pos with [hU] using [a]
  have afterSign := multiply_distance_bound c _ _ C D hD (character_unit r a) near
  have afterGaussian := distance_mul_left den hD (gaussian_inverse_square i U V j p z hU hV hj) afterSign
  have readL := (qmul_commutative (Γ := Γ) w (qmul c (inst2 f i x))).eqTrans
    (prime_sample_at f i r U V j p x z).eqSymm
  have readR := (qmul_commutative (Γ := Γ) w (qmul c (inst2 g i y))).eqTrans
    (prime_sample_at g i r U V j p y z).eqSymm
  exact distance_congr readL readR (.eqRefl _) (by dsimp only [a]; ipra_ring) afterGaussian

/-- Retain the reciprocal square of the actual time when transporting
entrywise coefficient errors through the finite Gaussian sum. -/
theorem theta_phase_transfer_at_time (f g : PTm 2) (N r U V j p x y z C D : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hD : Γ ⊢[PRAAx] le one D) (hj : Γ ⊢[PRAAx] le j one)
    (near : Γ ⊢[PRAAx] termsDistance f g N x y C D) :
    Γ ⊢[PRAAx] distanceBounded (thetaSum f N r U V j p x z) (thetaSum g N r U V j p y z)
      (two*((V*V)*C)) (U*U*D) := by
  let l := primeThetaBody (originalBody f)
  let m := primeThetaBody (originalBody g)
  let left := pairT r (originalData U V j p x z)
  let right := pairT r (originalData U V j p y z)
  let F := pairAddBody l (negativeBody m)
  let data := pairT left right
  let B := U*U*D
  let A := (V*V)*C
  have hB : Γ ⊢[PRAAx] le one B := by ipra_pos with [hU,hD] using [B]
  have rows : Γ ⊢[PRAAx] squareRows F zero N A B data := by
    unfold squareRows GaussianReciprocalSquareInterval.scaledRowsBoundedOn
    ipra_enter [hi] with [hU, hV, hD, hj, near] using [A, B, data, left, right, subst_originalData, subst_termsDistance]
    let sh (t : PTm n) := Syn.shift t
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh N) :: Γ.map Fm.shift
    have diff := term_distance_at f g (sh N) (sh x) (sh y) (sh C) (sh D) i near hi
    have row := phase_row_distance f g i (sh r) (sh U) (sh V) (sh j) (sh p) (sh x) (sh y) (sh z) (sh C) (sh D)
      hU hV hD hj diff
    have read := qsum_read_sub (Γ := Δ) l m i
      (pairT (sh r) (originalData (sh U) (sh V) (sh j) (sh p) (sh x) (sh z)))
      (pairT (sh r) (originalData (sh U) (sh V) (sh j) (sh p) (sh y) (sh z))) (.eqRefl _) (.eqRefl _)
    exact bound_congr read.eqSymm (.eqRefl _) (by dsimp only [sh, Syn.shift, i]; ipra_ring) row
  have total := prefix_bound F N A B data hN hB rows
  have difference := qsum_compile_sub (Γ := Γ) l m N left right (.eqRefl _) (.eqRefl _)
  exact bound_congr difference.eqSymm (.eqRefl _) (.eqRefl _) total

/-- Entrywise amplitude perturbations pass through both literal prime
phases and the original Gaussian weights at no cost growing with the
finite theta cutoff. -/
theorem theta_phase_transfer (f g : PTm 2) (N r U V T j p x y z C D : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V) (hD : Γ ⊢[PRAAx] le one D)
    (scale : Γ ⊢[PRAAx] le V (T*U)) (hj : Γ ⊢[PRAAx] le j one)
    (near : Γ ⊢[PRAAx] termsDistance f g N x y C D) :
    Γ ⊢[PRAAx] distanceBounded (thetaSum f N r U V j p x z) (thetaSum g N r U V j p y z)
      (two*(T*T)*C) D := by
  have hU := Common.one_le_of_pos (DiophantineNumberTheory.Coprime.pos_of_eq_mul
    (Common.pos_of_one_le (le_trans hV scale)) (.eqRefl (T*U)))
  have bound := theta_phase_transfer_at_time f g N r U V j p x y z C D hN hU hV hD hj near
  have hB : Γ ⊢[PRAAx] le one (U*U*D) := by ipra_pos with [hU,hD]
  have pay := mul_le_mul_right (two*C*D) (Common.mul_le_mul scale scale)
  exact distance_radius_mono _ _ _ _ _ _ hB hD
    (le_congr (by ipra_ring) (by ipra_ring) pay) bound

/-- The original selected primitive packet and its Möbius product can
both use later unshrunk native phase clocks in the actual theta sum. -/
theorem selected_theta_phase_transfer (Q o c s N r U V T p z : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (late : Γ ⊢[PRAAx] le (phaseClock (succ s)) c) (hN : Γ ⊢[PRAAx] le one N)
    (hV : Γ ⊢[PRAAx] le one V) (scale : Γ ⊢[PRAAx] le V (T*U)) :
    let x := nativeData Q o c s
    let y := data Q o s
    let j := thetaParity Q o
    let C := two*(T*T)*rowError
    Γ ⊢[PRAAx] distanceBounded (thetaSum rawCharacterBody N r U V j p x z) (thetaSum characterBody N r U V j p y z)
      C (unit s) ⋏ distanceBounded (thetaSum rawMobiusCharacterBody N r U V j p x z)
      (thetaSum mobiusCharacterBody N r U V j p y z) C (unit s) := by
  intro x y j C
  ipra_rcases (selected_phase_terms Q o c s N hQ ho late) as ⟨ordinary, mobius⟩
  exact .andI (theta_phase_transfer rawCharacterBody characterBody N r U V T j p x y z rowError (unit s)
    hN hV (unit_positive s) scale (theta_parity_le_one Q o) ordinary)
    (theta_phase_transfer rawMobiusCharacterBody mobiusCharacterBody N r U V T j p x y z rowError (unit s)
      hN hV (unit_positive s) scale (theta_parity_le_one Q o) mobius)

#print axioms theta_phase_transfer_at_time
#print axioms theta_phase_transfer
#print axioms selected_theta_phase_transfer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPhaseTransfer
