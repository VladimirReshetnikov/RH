import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDualClassFold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDualZeroFrequency
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeClassParity

/-! Complementary signed cutoff frequencies use the same native Gaussian
weights and clocks. Their combined transform reduces to twice the literal
positive-frequency prefix with an explicit finite error. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaBilateralDualPrefix

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterHalfTurnReadback (halfTurnClock)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open CharacterRootQuarterSeparation (halfTurnPrecision halfTurnDenominator)
open CharacterRootSeparation (separationPrecision separationDenominator)
open CharacterRootQuarterFactors (separationFactor)
open CharacterRootQuarterProduct (fourthPowerBudget)
open CharacterRootComplement (complementProductBudget)
open CharacterRootWrappedProduct (wrapBudget)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open GeneratedExponentTables (count subst_count)
open RawExponentTableProgram (totientT subst_totientT)
open RetainedPrimitivePacket (conductor primitiveOrdinal subst_conductor subst_primitiveOrdinal)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalConjugation (point)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalFiniteSum (sum sum_canonical multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (qzero qmul qadd qadd_canonical)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (multiply_distance_bound)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qzero_add qone_canonical)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalMatrixFiniteSums (minusOne negative_as_minusOne)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)
open MetricTactics (distance_refl)
open QSumTactics (qsum_distance_bounded qsum_distance_add_same)
open TwistThetaCandidateReadback (primeThetaBody)
open TwistThetaCharacterAmplitudes (rawCharacterBody)
open TwistThetaCoefficientPhaseTransfer (nativeData)
open TwistThetaDualClassFold (gaussianBody gaussian_at_parameter positiveFrequency positive_frequency_at dual_weighted_prefix)
open TwistThetaDualFourierPrefix (dualPrefix dual_prefix_theta original_gaussian_real_unit)
open TwistThetaDualZeroFrequency (zero_frequency_error)
open TwistThetaFiniteFourierFubini (data subst_data matrix weightedBody weighted_at weighted_fourier_fubini)
open TwistThetaGaussFourierIdentity (fourierBudget fourierUnitBudget)
open TwistThetaGaussFrequency (frequencySum)
open TwistThetaGaussNonunitFrequency (nonunitBudget)
open TwistThetaGaussUnitEnergy (gaussSum transformRadius sampleRadius multiplierBudget)
open TwistThetaGaussianParityVariation renaming sample → gaussianWeight
open TwistThetaNativeClassParity (negativeIndex subst_negativeIndex sign_bounded reflectionBudget fourierReflectionBudget native_fourier_parity)
open TwistThetaNativeParitySign (parityBit paritySign subst_paritySign selected_parity)
open TwistThetaOriginalCoefficients (originalData subst_originalData)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaRetainedPrimitiveData (thetaParity theta_parity_le_one)
open TwistPrimeResidues (half_at_class)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def negativeFrequency : PTm 2 :=
  negativeIndex (fstT (sndT (sndT (var 1)))) (succ (var 0))

theorem negative_frequency_at (P k U V j p z : PTm n) :
    Γ ⊢[PRAAx] inst2 negativeFrequency k (originalData U V j p P z) ≐ negativeIndex P (succ k) := by
  let x := originalData U V j p P z
  have read : Γ ⊢[PRAAx] fstT (sndT (sndT x)) ≐ P := by ipra_pair_simp using [x, originalData]
  change Γ ⊢[PRAAx] inst2 negativeFrequency k x ≐ _
  simp only [negativeFrequency, inst2, subst_negativeIndex, subst_fstT, subst_sndT, PTm.subst_succ,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (negativeIndex (var 0) (var 1) : PTm 2) with [read, .eqRefl _] using [subst_negativeIndex]

def negativePrefix (q o d c l N U V j p z : PTm n) : PTm n :=
  sum (weightedBody negativeFrequency gaussianBody) N (data q o d c l (originalData U V j p (q*d) z))

def centralTerm (q o d c l V j p z : PTm n) : PTm n :=
  qmul (gaussianWeight zero V j z p) (frequencySum q o d c l zero)

def bilateralPrefix (q o d c l N U V j p z : PTm n) : PTm n :=
  qadd (centralTerm q o d c l V j p z)
    (qadd (dualPrefix q o d c l N U V j p z)
      (qmul (paritySign j) (negativePrefix q o d c l N U V j p z)))

/-- The negative prefix is also exactly the fold of the original
class phases and original weights, with the modular negative frequencies. -/
theorem negative_prefix_by_classes (q o d c l N U V j p z : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFubini.rowFirst (matrix negativeFrequency gaussianBody) (q*d) N
      (data q o d c l (originalData U V j p (q*d) z)) ≐ negativePrefix q o d c l N U V j p z :=
  weighted_fourier_fubini negativeFrequency gaussianBody q o d c l N (originalData U V j p (q*d) z)

private theorem subst_frequency_sum {m : ℕ} (σ : Fin n → PTm m) (q o d c l k : PTm n) :
    Syn.subst σ (frequencySum q o d c l k) =
      frequencySum (Syn.subst σ q) (Syn.subst σ o) (Syn.subst σ d) (Syn.subst σ c) (Syn.subst σ l) (Syn.subst σ k) := by
  simp only [frequencySum, TwistThetaGaussPermutation.data, GaussianRationalFiniteSum.subst_sum, subst_pairT, PTm.subst_mul]

private theorem subst_separation_precision {m : ℕ} (σ : Fin n → PTm m) (H : PTm n) :
    Syn.subst σ (separationPrecision H) = separationPrecision (Syn.subst σ H) := by
  simp only [separationPrecision, GaussianRootSchedule.subst_binaryLength, PTm.subst_mul, PTm.subst_add,
    halfTurnDenominator, separationFactor, fourthPowerBudget, complementProductBudget, productBudget,
    two, one, PTm.subst_succ, PTm.subst_zero, pw, subst_ap2, PTm.subst_num]

private theorem subst_half_clock {m : ℕ} (σ : Fin n → PTm m) (H s : PTm n) :
    Syn.subst σ (halfTurnClock H s) = halfTurnClock (Syn.subst σ H) (Syn.subst σ s) := by
  simp only [halfTurnClock, phasePrecisionFloor, halfTurnPrecision, GaussianRootSchedule.subst_binaryLength,
    PTm.subst_mul, PTm.subst_add, halfTurnDenominator, separationFactor, fourthPowerBudget, cyclicProductBudget,
    wrapBudget, productBudget, two, one, PTm.subst_succ, PTm.subst_zero, pw, subst_ap2, PTm.subst_num]

private theorem subst_reflection_budget {m : ℕ} (σ : Fin n → PTm m) (q d : PTm n) :
    Syn.subst σ (fourierReflectionBudget q d) = fourierReflectionBudget (Syn.subst σ q) (Syn.subst σ d) := by
  simp only [fourierReflectionBudget, fourierBudget, fourierUnitBudget, nonunitBudget, transformRadius,
    sampleRadius, reflectionBudget, multiplierBudget, productBudget, cyclicProductBudget, wrapBudget,
    separationDenominator, halfTurnDenominator, separationFactor, subst_totientT, two, one,
    PTm.subst_succ, PTm.subst_zero, PTm.subst_num, PTm.subst_mul, PTm.subst_add, pw, subst_ap2]

private theorem negative_weighted_row (Q target d c l U V p z i s : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ht : Γ ⊢[PRAAx] lt target (count Q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hr : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (hcop : Γ ⊢[PRAAx] gcd (conductor Q target) d ≐ one)
    (hs : Γ ⊢[PRAAx] le (separationPrecision (totientT (conductor Q target))) s)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c)
    (hHalf : Γ ⊢[PRAAx] le (halfTurnClock (totientT (conductor Q target)) s) c)
    (hV : Γ ⊢[PRAAx] le one V) :
    let q := conductor Q target
    let o := primitiveOrdinal Q target
    let j := thetaParity Q target
    let x := data q o d c l (originalData U V j p (q*d) z)
    Γ ⊢[PRAAx] distanceBounded (inst2 (weightedBody negativeFrequency gaussianBody) i x)
      (inst2 (multiplyBody (weightedBody positiveFrequency gaussianBody)) i (pairT (paritySign j) x))
      (fourierReflectionBudget q d) (unit s) := by
  intro q o j x
  let P := q*d
  let source := originalData U V j p P z
  let W := gaussianWeight (succ i*U) V j z p
  let S := paritySign j
  let F := frequencySum q o d c l (succ i)
  let Fneg := frequencySum q o d c l (negativeIndex P (succ i))
  have weight := gaussian_at_parameter (Γ := Γ) i U V j p P z
  have negativeAt := weighted_at (Γ := Γ) negativeFrequency gaussianBody q o d c l i source
  have positiveAt := weighted_at (Γ := Γ) positiveFrequency gaussianBody q o d c l i source
  rw [positive_frequency_at] at positiveAt
  have readFrequency : Γ ⊢[PRAAx] frequencySum q o d c l (inst2 negativeFrequency i source) ≐ Fneg := by
    ipra_congr (frequencySum (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl q, .eqRefl o, .eqRefl d, .eqRefl c, .eqRefl l, negative_frequency_at P i U V j p z]
      using [subst_frequency_sum]
  have lhs := negativeAt.eqTrans (qmul_congr weight readFrequency)
  have rhs := (multiply_body_at (Γ := Γ) (weightedBody positiveFrequency gaussianBody) S i x).eqTrans
    ((qmul_congr (.eqRefl S) (positiveAt.eqTrans (qmul_congr weight (.eqRefl F)))).eqTrans
      ((qmul_associative S W F).eqSymm.eqTrans
        ((qmul_congr (qmul_commutative S W) (.eqRefl F)).eqTrans (qmul_associative W S F))))
  have raw := native_fourier_parity Q target d c l (succ i) s hQ ht hd hr hcop hs hc hHalf
  have upper := (original_gaussian_real_unit (succ i*U) V j z p hV (theta_parity_le_one Q target)).andE₂
  exact distance_congr lhs.eqSymm rhs.eqSymm (.eqRefl _) (.eqRefl _)
    (multiply_distance_bound W Fneg (qmul S F) _ _ (unit_positive s) upper raw)

/-- With the actual Gaussian samples as weights, the negative-frequency
prefix is the original parity sign times the positive-frequency prefix. -/
theorem negative_prefix_parity (Q target d c l N U V p z s : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ht : Γ ⊢[PRAAx] lt target (count Q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hr : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (hcop : Γ ⊢[PRAAx] gcd (conductor Q target) d ≐ one)
    (hs : Γ ⊢[PRAAx] le (separationPrecision (totientT (conductor Q target))) s)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c)
    (hHalf : Γ ⊢[PRAAx] le (halfTurnClock (totientT (conductor Q target)) s) c)
    (hV : Γ ⊢[PRAAx] le one V) :
    let q := conductor Q target
    let o := primitiveOrdinal Q target
    let j := thetaParity Q target
    Γ ⊢[PRAAx] distanceBounded (negativePrefix q o d c l N U V j p z)
      (qmul (paritySign j) (dualPrefix q o d c l N U V j p z)) (N*fourierReflectionBudget q d) (unit s) := by
  intro q o j
  let x := data q o d c l (originalData U V j p (q*d) z)
  let S := paritySign j
  let g := weightedBody positiveFrequency gaussianBody
  have copShift : Γ.map Fm.shift ⊢[PRAAx] gcd (conductor (Syn.shift Q) (Syn.shift target)) (Syn.shift d) ≐ one := by
    simpa only [Syn.shift, subst_conductor] using Gcd.shift_coprime hcop
  have rows := qsum_distance_bounded (weightedBody negativeFrequency gaussianBody) (multiplyBody g) N x (pairT S x)
    (fourierReflectionBudget q d) (unit s) (unit_positive s) (by
      ipra_enter [_live] with [hQ, ht, hd, hr, hs, hc, hHalf, hV] using
        [x, S, q, o, j, thetaParity, subst_conductor, subst_primitiveOrdinal, subst_count,
          RawExponentTableProgram.subst_rawDigit, GeneratedExponentTables.subst_rawAt, subst_totientT,
          subst_paritySign, subst_originalData, subst_data, subst_pairT, PTm.subst_mul, subst_eqb,
          LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_prime, subst_separation_precision, subst_half_clock,
          phasePrecisionFloor, subst_reflection_budget, unit, pw, subst_ap2, PTm.subst_num]
      let sh (t : PTm n) := Syn.shift t
      exact negative_weighted_row (sh Q) (sh target) (sh d) (sh c) (sh l) (sh U) (sh V) (sh p) (sh z) (var 0) (sh s)
        hQ ht hd hr copShift.wk hs hc hHalf hV)
  have finish := (sum_multiply (Γ := Γ) g S N x).eqTrans
    (qmul_congr (.eqRefl S) (dual_weighted_prefix q o d c l N U V j p (q*d) z))
  exact distance_congr (.eqRefl _) finish (.eqRefl _) (.eqRefl _) rows

private theorem sign_squared (j : PTm n) (hj : Γ ⊢[PRAAx] (j ≐ zero) ⋎ (j ≐ one)) :
    Γ ⊢[PRAAx] qmul (paritySign j) (paritySign j) ≐ qone := by
  ipra_rcases hj as even | odd
  · have sign : (j ≐ zero) :: Γ ⊢[PRAAx] paritySign j ≐ qone := sel_zero even
    exact (qmul_congr sign sign).eqTrans (qmul_one_right qone qone_canonical)
  · have sign : (j ≐ one) :: Γ ⊢[PRAAx] paritySign j ≐ minusOne := sel_one odd
    exact (qmul_congr sign sign).eqTrans ((negative_as_minusOne minusOne).eqSymm.eqTrans
      (GaussianDeterminantSignTransport.negative_involution qone qone_canonical))

def bilateralBudget (q d N : PTm n) : PTm n :=
  nonunitBudget q d+N*fourierReflectionBudget q d+(N*fourierBudget q d+N*fourierBudget q d)

/-- The signed two-sided Fourier prefix, including its actual central
Gaussian term, is twice the Gauss multiple of the conjugate of the
literal original theta prefix to the stated dyadic precision. -/
theorem bilateral_prefix_theta (Q target d c l N U V p z s : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ht : Γ ⊢[PRAAx] lt target (count Q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hr : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (hcop : Γ ⊢[PRAAx] gcd (conductor Q target) d ≐ one)
    (hs : Γ ⊢[PRAAx] le (separationPrecision (totientT (conductor Q target))) s)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c)
    (hHalf : Γ ⊢[PRAAx] le (halfTurnClock (totientT (conductor Q target)) s) c)
    (hV : Γ ⊢[PRAAx] le one V) :
    let q := conductor Q target
    let o := primitiveOrdinal Q target
    let j := thetaParity Q target
    let θ := qmul (gaussSum q o d c l) (point (thetaSum rawCharacterBody N d U V j p (nativeData Q target c s) z))
    Γ ⊢[PRAAx] distanceBounded (bilateralPrefix q o d c l N U V j p z) (qadd θ θ) (bilateralBudget q d N) (unit s) := by
  intro q o j θ
  let X := dualPrefix q o d c l N U V j p z
  let Y := negativePrefix q o d c l N U V j p z
  let S := paritySign j
  let A := N*fourierReflectionBudget q d
  let C := N*fourierBudget q d
  let D := unit s
  have hD := unit_positive (Γ := Γ) s
  have hj := theta_parity_le_one (Γ := Γ) Q target
  have hodd := (half_at_class d hr).andE₂
  have bit : Γ ⊢[PRAAx] (j ≐ zero) ⋎ (j ≐ one) := by
    change Γ ⊢[PRAAx] (thetaParity Q target ≐ zero) ⋎ (thetaParity Q target ≐ one)
    rw [← selected_parity]
    exact Common.eqb_zero_or_one _ _
  have negNear := negative_prefix_parity Q target d c l N U V p z s hQ ht hd hr hcop hs hc hHalf hV
  have negSigned := multiply_distance_bound S Y (qmul S X) A D hD (sign_bounded j bit) negNear
  have canon : Γ ⊢[PRAAx] GaussianRationalHorner.canonical X :=
    sum_canonical (TwistThetaOriginalCoefficients.originalBody TwistThetaDualFourierPrefix.coefficientBody) N
      (originalData U V j p (TwistThetaDualFourierPrefix.frequencyData q o d c l) z)
  have undone : Γ ⊢[PRAAx] qmul S (qmul S X) ≐ X :=
    (qmul_associative _ _ _).eqSymm.eqTrans ((qmul_congr (sign_squared j bit) (.eqRefl X)).eqTrans
      ((qmul_commutative qone X).eqTrans (qmul_one_right X canon)))
  have posNear : Γ ⊢[PRAAx] distanceBounded X θ C D :=
    dual_prefix_theta Q target d c l N U V j p z s hQ ht hd hodd hcop hs hc hV hj
  have central := zero_frequency_error Q target d c l V j p z s hQ ht hd hodd hcop hV hj hs hc
  have twoSides : Γ ⊢[PRAAx] distanceBounded (qadd X (qmul S Y)) (qadd X X) A D :=
    distance_congr (.eqRefl _) (qadd_congr (.eqRefl X) undone) (zero_add A) (.eqRefl D)
      (qsum_distance_add_same hD (distance_refl (A := zero) hD) negSigned)
  have paired := qsum_distance_add_same hD central twoSides
  have removeZero := qzero_add (Γ := Γ) (qadd X X) (qadd_canonical X X)
  have reduce := distance_congr (.eqRefl _) removeZero (.eqRefl _) (.eqRefl _) paired
  exact distance_triangle_same _ _ _ _ _ _ hD reduce (qsum_distance_add_same hD posNear posNear)

#print axioms negative_prefix_by_classes
#print axioms negative_prefix_parity
#print axioms bilateral_prefix_theta

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaBilateralDualPrefix
