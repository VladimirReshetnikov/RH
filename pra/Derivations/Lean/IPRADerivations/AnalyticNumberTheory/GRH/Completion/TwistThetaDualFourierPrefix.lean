import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianRealPolynomial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussFourierIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCoefficientPhaseTransfer

/-! The finite sum on the frequency side of Poisson, at the original
Gaussian clocks, has the Gauss sum times the conjugated native theta
prefix as its quantitative comparison. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDualFourierPrefix

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum (subst_gcd')
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open CharacterRootSeparation (separationPrecision separationDenominator)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalConjugation (point point_congr point_embed point_mul subst_point)
open GaussianRationalConjugationFiniteOperations (pointBody point_body_at point_sum)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum subst_sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (qmul ofGaussian_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open PrimeRemainderRealPolynomial (radius_axis)
open GaussianReciprocalHorner (qmul_associative)
open GeneratedExponentTables (count subst_count)
open QSumTactics (qsum_distance_bounded)
open RationalGaussianEmbedding (canonical_axis_roundtrip)
open RawExponentTableProgram (totientT subst_totientT)
open RetainedPrimitivePacket (conductor primitiveOrdinal subst_conductor subst_primitiveOrdinal)
open TwistThetaCandidateReadback (primeThetaBody)
open TwistThetaCharacterAmplitudes (characterData subst_characterData rawCharacterBody)
open TwistThetaCoefficientPhaseTransfer (nativeData)
open TwistThetaGaussFourierIdentity (fourierUnitBudget fourierBudget native_fourier_identity)
open TwistThetaGaussNonunitFrequency (nonunitBudget)
open TwistThetaGaussFrequency (frequencySum frequencyBody)
open TwistThetaGaussUnitEnergy (gaussSum transformRadius sampleRadius multiplierBudget)
open TwistThetaGaussianEnvelope (weightNumerator weightDenominator envelope)
open TwistThetaGaussianParityVariation renaming sample → gaussianWeight
open TwistThetaGaussianReadback (weight_readback)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard)
open TwistThetaOriginalCoefficients (originalBody originalData original_body_at subst_originalData)
open TwistThetaOriginalGaussian (piClock weightCutoff weight_cutoff_guard weight_at)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaResidueClasses (native_theta_row)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The actual finite reciprocal-exponential Gaussian observation is a
real point in the closed unit disk at either parity. -/
theorem original_gaussian_real_unit (A V j z p : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one) :
    let w := gaussianWeight A V j z p
    Γ ⊢[PRAAx] (point w ≐ w) ⋏ bounded w one one := by
  intro w
  let t := piClock A z p
  let K := weightCutoff A z p
  let C := weightNumerator A V (piNumerator t) (piDenominator t) j K
  let D := weightDenominator A V (piNumerator t) (piDenominator t) j K
  have hk := weight_cutoff_guard (Γ := Γ) A z p
  ipra_rcases pi_guard (Γ := Γ) t as ⟨hD, hPi⟩
  ipra_rcases envelope A V (piNumerator t) (piDenominator t) j K hV hD hPi hj hk as ⟨den, cap, _⟩
  have read : Γ ⊢[PRAAx] w ≐ radiusPoint C D :=
    (weight_at A V j z p hV).eqTrans (weight_readback A V (piNumerator t) (piDenominator t) j K hV hD hPi hk)
  have axis := canonical_axis_roundtrip (radiusPoint C D) (ofGaussian_canonical _ _ den) (radius_axis C D den)
  have fixed := (point_congr (read.eqTrans axis.eqSymm)).eqTrans
    ((point_embed _).eqTrans (axis.eqTrans read.eqSymm))
  have upper := bounded_radius_mono w C D one one den (le_refl one)
    (le_congr (Common.mul_one_right C).eqSymm (one_mul D).eqSymm cap)
    (GaussianRationalReciprocal.bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) (radius_bounded C D den))
  exact .andI fixed upper

def frequencyData (q o d c l : PTm n) : PTm n := pairT (pairT q o) (pairT (pairT d c) l)
ipra_subst frequencyData

def coefficientBody : PTm 2 :=
  let x := var 1
  let qo := fstT x
  let dc := fstT (sndT x)
  frequencySum (fstT qo) (sndT qo) (fstT dc) (sndT dc) (sndT (sndT x)) (succ (var 0))

private theorem subst_frequency_sum {m : ℕ} (σ : Fin n → PTm m) (q o d c l k : PTm n) :
    Syn.subst σ (frequencySum q o d c l k) =
      frequencySum (Syn.subst σ q) (Syn.subst σ o) (Syn.subst σ d) (Syn.subst σ c) (Syn.subst σ l) (Syn.subst σ k) := by
  simp only [frequencySum, TwistThetaGaussPermutation.data, subst_sum, subst_pairT, PTm.subst_mul]

theorem coefficient_at (q o d c l i : PTm n) :
    Γ ⊢[PRAAx] inst2 coefficientBody i (frequencyData q o d c l) ≐ frequencySum q o d c l (succ i) := by
  let x := frequencyData q o d c l
  have qr : Γ ⊢[PRAAx] fstT (fstT x) ≐ q := by ipra_pair_simp using [x, frequencyData]
  have ord : Γ ⊢[PRAAx] sndT (fstT x) ≐ o := by ipra_pair_simp using [x, frequencyData]
  have dr : Γ ⊢[PRAAx] fstT (fstT (sndT x)) ≐ d := by ipra_pair_simp using [x, frequencyData]
  have cr : Γ ⊢[PRAAx] sndT (fstT (sndT x)) ≐ c := by ipra_pair_simp using [x, frequencyData]
  have lr : Γ ⊢[PRAAx] sndT (sndT x) ≐ l := by ipra_pair_simp using [x, frequencyData]
  change Γ ⊢[PRAAx] inst2 coefficientBody i x ≐ _
  simp only [coefficientBody, inst2, subst_frequency_sum, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, PTm.subst_succ]
  ipra_congr (frequencySum (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [qr, ord, dr, cr, lr, .eqRefl _] using [subst_frequency_sum]

def dualPrefix (q o d c l N U V j p z : PTm n) : PTm n :=
  sum (originalBody coefficientBody) N (originalData U V j p (frequencyData q o d c l) z)

private theorem weighted_fourier_distance (W F C τ A D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hr : Γ ⊢[PRAAx] point W ≐ W)
    (hw : Γ ⊢[PRAAx] bounded W one one)
    (hf : Γ ⊢[PRAAx] distanceBounded F (qmul (point C) τ) A D) :
    Γ ⊢[PRAAx] distanceBounded (qmul F W) (qmul τ (point (qmul C W))) A D := by
  let B := point C
  have reorder : Γ ⊢[PRAAx] qmul τ (point (qmul C W)) ≐ qmul W (qmul B τ) :=
    (qmul_congr (.eqRefl τ) ((point_mul C W).eqTrans (qmul_congr (.eqRefl B) hr))).eqTrans
      ((qmul_associative τ B W).eqSymm.eqTrans
        ((qmul_congr (qmul_commutative τ B) (.eqRefl W)).eqTrans (qmul_commutative (qmul B τ) W)))
  exact distance_congr (qmul_commutative W F) reorder.eqSymm (one_mul A) (.eqRefl D)
    (distance_mul_left_one hD hw hf)

set_option maxHeartbeats 600000 in
private theorem dual_row (Q target d c l U V j p z i s : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ht : Γ ⊢[PRAAx] lt target (count Q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hcop : Γ ⊢[PRAAx] gcd (conductor Q target) d ≐ one)
    (hs : Γ ⊢[PRAAx] le (separationPrecision (totientT (conductor Q target))) s)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c)
    (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one) :
    let q := conductor Q target
    let o := primitiveOrdinal Q target
    let τ := gaussSum q o d c l
    let body := primeThetaBody (originalBody rawCharacterBody)
    let x := pairT d (originalData U V j p (characterData q o c s) z)
    Γ ⊢[PRAAx] distanceBounded
      (inst2 (originalBody coefficientBody) i (originalData U V j p (frequencyData q o d c l) z))
      (inst2 (multiplyBody (pointBody body)) i (pairT τ x)) (fourierBudget q d) (unit s) := by
  intro q o τ body x
  let W := gaussianWeight (succ i*U) V j z p
  let F := frequencySum q o d c l (succ i)
  let C := TwistThetaResidueClasses.nativeTwist q o d c (succ i)
  let X := frequencyData q o d c l
  have hW := original_gaussian_real_unit (succ i*U) V j z p hV hj
  have original : Γ ⊢[PRAAx] inst2 (originalBody coefficientBody) i (originalData U V j p X z) ≐
      qmul (inst2 coefficientBody i X) W :=
    original_body_at coefficientBody i U V j p X z
  have left : Γ ⊢[PRAAx] inst2 (originalBody coefficientBody) i (originalData U V j p X z) ≐ qmul F W :=
    original.eqTrans (qmul_congr (coefficient_at q o d c l i) (.eqRefl W))
  have theta : Γ ⊢[PRAAx] inst2 body i x ≐ qmul C W := native_theta_row q o d c s i U V j p z
  have read := multiply_body_at (Γ := Γ) (pointBody body) τ i x
  rw [point_body_at] at read
  have right : Γ ⊢[PRAAx] inst2 (multiplyBody (pointBody body)) i (pairT τ x) ≐ qmul τ (point (qmul C W)) :=
    read.eqTrans (qmul_congr (.eqRefl τ) (point_congr theta))
  have fourier : Γ ⊢[PRAAx] distanceBounded F (qmul (point C) τ) (fourierBudget q d) (unit s) :=
    native_fourier_identity Q target d c l (succ i) s hQ ht hd hodd hcop hs hc
  exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _)
    (weighted_fourier_distance W F C τ _ _ (unit_positive s) hW.andE₁ hW.andE₂ fourier)

private theorem subst_separation_precision {m : ℕ} (σ : Fin n → PTm m) (H : PTm n) :
    Syn.subst σ (separationPrecision H) = separationPrecision (Syn.subst σ H) := by
  simp only [separationPrecision, GaussianRootSchedule.subst_binaryLength, PTm.subst_mul, PTm.subst_add,
    CharacterRootQuarterSeparation.halfTurnDenominator, CharacterRootQuarterFactors.separationFactor,
    CharacterRootQuarterProduct.fourthPowerBudget, CharacterRootComplement.complementProductBudget,
    productBudget, two, one, PTm.subst_succ, PTm.subst_zero, pw, subst_ap2, PTm.subst_num]

private theorem subst_fourier_budget {m : ℕ} (σ : Fin n → PTm m) (q d : PTm n) :
    Syn.subst σ (fourierBudget q d) = fourierBudget (Syn.subst σ q) (Syn.subst σ d) := by
  simp only [fourierBudget, fourierUnitBudget, nonunitBudget, transformRadius, sampleRadius,
    multiplierBudget, productBudget, cyclicProductBudget, CharacterRootWrappedProduct.wrapBudget,
    separationDenominator, CharacterRootQuarterSeparation.halfTurnDenominator,
    CharacterRootQuarterFactors.separationFactor, subst_totientT, two, one, PTm.subst_succ, PTm.subst_zero,
    PTm.subst_num, PTm.subst_mul, PTm.subst_add, pw, subst_ap2]

/-- Sum the native frequency comparisons with the very same Gaussian
observations as the original theta prefix. -/
theorem dual_prefix_theta (Q target d c l N U V j p z s : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ht : Γ ⊢[PRAAx] lt target (count Q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hcop : Γ ⊢[PRAAx] gcd (conductor Q target) d ≐ one)
    (hs : Γ ⊢[PRAAx] le (separationPrecision (totientT (conductor Q target))) s)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c)
    (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one) :
    let q := conductor Q target
    let o := primitiveOrdinal Q target
    Γ ⊢[PRAAx] distanceBounded (dualPrefix q o d c l N U V j p z)
      (qmul (gaussSum q o d c l) (point (thetaSum rawCharacterBody N d U V j p (nativeData Q target c s) z)))
      (N*fourierBudget q d) (unit s) := by
  intro q o
  let τ := gaussSum q o d c l
  let body := primeThetaBody (originalBody rawCharacterBody)
  let x := pairT d (originalData U V j p (characterData q o c s) z)
  have copShift : Γ.map Fm.shift ⊢[PRAAx] gcd (conductor (Syn.shift Q) (Syn.shift target)) (Syn.shift d) ≐ one := by
    simpa only [Syn.shift, subst_conductor] using Gcd.shift_coprime hcop
  have rows := qsum_distance_bounded (originalBody coefficientBody) (multiplyBody (pointBody body)) N
    (originalData U V j p (frequencyData q o d c l) z) (pairT τ x) (fourierBudget q d) (unit s) (unit_positive s) (by
      ipra_enter [_live] with [hQ, ht, hd, hodd, hs, hc, hV, hj] using
        [q, o, τ, x, TwistThetaGaussUnitEnergy.gaussSum, TwistThetaGaussPermutation.data, subst_sum, subst_pairT,
          subst_conductor, subst_primitiveOrdinal, subst_count, subst_frequencyData, subst_characterData,
          subst_originalData, LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_prime, par, subst_totientT,
          subst_separation_precision, phasePrecisionFloor, subst_fourier_budget, PTm.subst_mul, unit, pw, subst_ap1, subst_ap2]
      let sh (r : PTm n) := Syn.shift r
      exact dual_row (sh Q) (sh target) (sh d) (sh c) (sh l) (sh U) (sh V) (sh j) (sh p) (sh z) (var 0) (sh s)
        hQ ht hd hodd copShift.wk hs hc hV hj)
  have after := (sum_multiply (Γ := Γ) (pointBody body) τ N x).eqTrans
    (qmul_congr (.eqRefl τ) (point_sum body N x).eqSymm)
  exact distance_congr (.eqRefl _) after (.eqRefl _) (.eqRefl _) rows

#print axioms original_gaussian_real_unit
#print axioms dual_prefix_theta

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDualFourierPrefix
