import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightMellinPolynomial
import IPRADerivations.Analysis.Polynomials.Coefficients.GaussianRationalCoefficientScaling
import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianLocalPolynomialFold
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.LogicTactics

/-! Pay the finite polynomial comparison for the complete right-edge theta grid. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightMellinFamilyPolynomial

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLocalPolynomialFold
  (fold lengthRows fold_length fold_evaluation sumValues value_row_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ComplexLogarithmRemainder (re)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerIntegrandName (coefficient)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalCoefficientScaling (scaled scaled_length evaluation_linearity)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono_den distance_radius_mono distance_triangle_same)
open GaussianRationalFubini (columnFirst column_sum_at)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalRoundedPower (multiply_distance_bound)
open TwistThetaAmplitudes (unitAmplitudes amplitude_at)
open TwistThetaCandidateReadback (primeCharacter)
open TwistThetaMellinAffinePower (centered)
open TwistThetaMellinFrozenPower (cutoff precision)
open TwistThetaOriginalTruncation (character_unit)
open TwistThetaRightMellinPolynomial (columnPolynomial logCap named_column_distance)
open TwistThetaRightNamedKernel (named_quadrature_distance)
open TwistThetaRightOriginGrid (gridData originGrid)
open TwistThetaRightPhase (gridPhase)
open TwistThetaRightTimeKernel (column_factor)
open TwistThetaRightTransposition (matrixBody coefficient_first)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def thetaFactor (f : PTm 2) (k d x : PTm n) : PTm n := qmul (primeCharacter d (succ k)) (inst2 f k x)
private def weightedColumn (f : PTm 2) (k H d V j p x z M L r : PTm n) : PTm n :=
  scaled (columnPolynomial H k V j p z M L r) (thetaFactor f k d x)

ipra_subst thetaFactor
ipra_subst TwistThetaRightMellinPolynomial.columnPolynomial
ipra_subst weightedColumn

private def polynomialData (H N d V j p x z M L r : PTm n) : PTm n :=
  pairT (pairT (pairT H M) (pairT L r)) (gridData N d V j p x z zero)
private def polynomialBody (f : PTm 2) : PTm 2 :=
  let t := fstT (var 1)
  let y := sndT (var 1)
  let u := fstT (sndT y)
  let v := sndT (sndT y)
  let a := fstT (fstT v)
  let b := sndT (fstT v)
  weightedColumn f (var 0) (fstT (fstT t)) (sndT (fstT y)) (fstT u) (sndT u) a b
    (fstT (sndT v)) (sndT (fstT t)) (fstT (sndT t)) (sndT (sndT t))
private def columns (f : PTm 2) (H N d V j p x z M L r : PTm n) : PTm n :=
  sequence (polynomialBody f) N (polynomialData H N d V j p x z M L r)

def familyPolynomial (f : PTm 2) (H N d V j p x z M L r : PTm n) : PTm n :=
  fold (columns f H N d V j p x z M L r) (succ (cutoff M L r)) N

ipra_subst polynomialData
ipra_subst columns

theorem family_length (f : PTm 2) (H N d V j p x z M L r : PTm n) :
    Γ ⊢[PRAAx] length (familyPolynomial f H N d V j p x z M L r) ≐ succ (cutoff M L r) := fold_length _ _ _

private theorem column_at (f : PTm 2) (k H N d V j p x z M L r : PTm n) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] entry (columns f H N d V j p x z M L r) k ≐ weightedColumn f k H d V j p x z M L r := by
  refine (sequence_decode (polynomialBody f) hk).eqTrans ?_
  change Γ ⊢[PRAAx] Syn.subst ![k, polynomialData H N d V j p x z M L r] (polynomialBody f) ≐ _
  simp only [polynomialBody, subst_weightedColumn, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_pair_simp using [polynomialData, gridData]

private theorem weighted_column_length (f : PTm 2) (k H d V j p x z M L r : PTm n) :
    Γ ⊢[PRAAx] length (weightedColumn f k H d V j p x z M L r) ≐ succ (cutoff M L r) :=
  (scaled_length _ _).eqTrans (GaussianAffineExponentialFold.polynomial_fold_length _ _ _ _)

private theorem kernel_polynomial_distance (H k V j p z M L r w B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one)
    (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B))
    (hM : Γ ⊢[PRAAx] bounded (coefficient (shifted w B) B) M one)
    (hL : Γ ⊢[PRAAx] le (logCap H V) L) :
    Γ ⊢[PRAAx] distanceBounded
      (TwistThetaRightTimeKernel.quadrature gridPhase H k V j p z (TwistThetaRightPhase.gridData (precision M r) w B V))
      (evaluate (columnPolynomial H k V j p z M L r) (centered (shifted w B) B))
      (H*(num 5*V+num 10*H)) (V*(V*unit r)) := by
  let U := unit r
  let U' := unit (precision M r)
  let D := V*(V*U)
  let D' := V*(V*U')
  have hU := unit_positive (Γ := Γ) r
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hV, hU] using [D]
  have hD' : Γ ⊢[PRAAx] le one D' := by ipra_pos with [hV, unit_positive (precision M r)] using [D']
  have ref : Γ ⊢[PRAAx] le D D' :=
    mul_le_mul_left V (mul_le_mul_left V (pw_le_pw_exp Common.one_le_two (le_add_right r _)))
  have a := distance_radius_mono_den hD ref (distance_symmetric _ _ _ _ hD'
    (named_quadrature_distance H k V j p z (precision M r) w B hB hV hj hw))
  have hVU := Common.one_le_mul V U hV hU
  have b := distance_radius_mono _ _ _ _ (num 3*H*V) D hVU hD
    (le_congr (by unfold D; ipra_ring) (.eqRefl _) (le_refl ((num 3*H*V)*(V*U))))
    (named_column_distance H k V j p z M L r w B hB hV hj hM hL)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) (distance_triangle_same _ _ _ _ _ _ hD a b)

/-- The original native right-edge time grid and the stored polynomial
agree within one explicit error at the same rational target. -/
theorem native_grid_distance (f : PTm 2) (H N d V j p x z M L r w B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one)
    (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B))
    (hM : Γ ⊢[PRAAx] bounded (coefficient (shifted w B) B) M one)
    (hL : Γ ⊢[PRAAx] le (logCap H V) L) (hA : Γ ⊢[PRAAx] unitAmplitudes f N x) :
    Γ ⊢[PRAAx] distanceBounded
      (originGrid f gridPhase H N d V j p x z (TwistThetaRightPhase.gridData (precision M r) w B V))
      (evaluate (familyPolynomial f H N d V j p x z M L r) (centered (shifted w B) B))
      (N*(H*(num 5*V+num 10*H))) (V*(V*unit r)) := by
  let K := cutoff M L r
  let P := columns f H N d V j p x z M L r
  let Q := centered (shifted w B) B
  let y := TwistThetaRightPhase.gridData (precision M r) w B V
  let D := V*(V*unit r)
  have hDen : Γ ⊢[PRAAx] le one D := by ipra_pos with [hV, unit_positive (Γ := Γ) r] using [D]
  have len : Γ ⊢[PRAAx] lengthRows P (succ K) N := by
    ipra_enter [hi] using [P, K, Syn.shift]
    let s (t : PTm n) := Syn.shift t
    exact (congrFst (column_at f (var 0) (s H) (s N) (s d) (s V) (s j) (s p) (s x) (s z) (s M) (s L) (s r) hi)).eqTrans
      (weighted_column_length f (var 0) (s H) (s d) (s V) (s j) (s p) (s x) (s z) (s M) (s L) (s r))
  have dist : Γ ⊢[PRAAx] distanceBounded
      (columnFirst (matrixBody f gridPhase) H N (gridData N d V j p x z y))
      (sumValues P N Q) (N*(H*(num 5*V+num 10*H))) D := by
    refine QSumTactics.qsum_distance_bounded (GaussianRationalFubini.columnSumBody (matrixBody f gridPhase))
      PrimeRemainderLocalPolynomialFold.valueBody N (pairT H (gridData N d V j p x z y)) (pairT P Q) _ D hDen ?_
    ipra_enter [hi] with [hB, hV, hj, hw, hM, hL, hA, hDen] using [P, Q, y, D, Syn.shift]
    ipra_scope i sh Δ
    let Y := TwistThetaRightPhase.gridData (precision (sh M) (sh r)) (sh w) (sh B) (sh V)
    let pt := centered (shifted (sh w) (sh B)) (sh B)
    let tab := columns f (sh H) (sh N) (sh d) (sh V) (sh j) (sh p) (sh x) (sh z) (sh M) (sh L) (sh r)
    let weight := thetaFactor f i (sh d) (sh x)
    have bound : Δ ⊢[PRAAx] bounded weight one one := by
      exact GaussianRationalReciprocal.bound_congr (.eqRefl _) (one_mul one) (.eqRefl _)
        (GaussianRationalReciprocal.bounded_product_one (character_unit (sh d) (succ i)) (amplitude_at f (sh N) (sh x) i hA hi))
    have near := multiply_distance_bound weight _ _ _ _ hDen bound
      (kernel_polynomial_distance (sh H) i (sh V) (sh j) (sh p) (sh z) (sh M) (sh L) (sh r) (sh w) (sh B) hB hV hj hw hM hL)
    have phaseRead := (column_sum_at (Γ := Δ) (matrixBody f gridPhase) i (sh H)
      (gridData (sh N) (sh d) (sh V) (sh j) (sh p) (sh x) (sh z) Y)).eqTrans
      (column_factor f gridPhase (sh H) (sh N) i (sh d) (sh V) (sh j) (sh p) (sh x) (sh z) Y)
    have storedRead := (value_row_at (Γ := Δ) tab pt i).eqTrans
      ((GaussianRationalTranslation.evaluate_congr (column_at f i (sh H) (sh N) (sh d) (sh V) (sh j)
        (sh p) (sh x) (sh z) (sh M) (sh L) (sh r) hi) (.eqRefl _)).eqTrans (evaluation_linearity _ _ pt))
    simpa only [GaussianRationalFubini.column_sum_body_at, sh, D, Y, pt, tab, Syn.shift] using
      distance_congr phaseRead.eqSymm storedRead.eqSymm (.eqRefl _) (.eqRefl _) near
  exact distance_congr (coefficient_first f gridPhase H N d V j p x z y).eqSymm
    (fold_evaluation P (succ K) N Q len).eqSymm (.eqRefl _) (.eqRefl _) dist

#print axioms native_grid_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightMellinFamilyPolynomial
