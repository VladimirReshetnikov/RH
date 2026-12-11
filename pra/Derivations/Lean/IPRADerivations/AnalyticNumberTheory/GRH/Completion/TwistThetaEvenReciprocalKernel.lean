import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaEvenDualKernel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNamedEvenCoefficient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddReciprocalKernel

/-! The same five clocks suffice in either parity. In the even case
one physical reciprocal factor remains outside the original kernel. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaEvenReciprocalKernel

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_same)
open GaussianFourierCofinalTransform (initialReference)
open GaussianFourierGaussianRecurrence (gaussian)
open GaussianPositiveRationalLogarithm (fraction subst_fraction)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open QSumTactics (qsum_distance_bounded qsum_distance_add_same)
open RetainedCharacterDyadicRadius (phaseClock)
open TwistThetaEvenDualKernel (body body_at center kernel)
open TwistThetaEvenModeDecay (modelPrefix row row_at phaseSum phase_bound)
open TwistThetaFrozenGaussianMass (numerator denominator)
open TwistThetaGaussianParityVariation (sample subst_sample)
open TwistThetaGaussianSchedule (piNumerator piDenominator)
open TwistThetaNamedEvenCoefficient (sample_zero)
open TwistThetaNamedGaussianBilateral (subst_rootDenominator subst_numerator subst_denominator)
open TwistThetaOddModePairs (branch branch_at phaseData)
open TwistThetaOddModePhase (mode_bound)
open TwistThetaOddReciprocalKernel (modelData subst_modelData)
open TwistThetaOddReciprocalPayment (scale charge subst_charge gaussian_paid)
open TwistThetaOrdinaryDualKernel (data subst_data)
open TwistThetaPeriodizedCofinalModels (model_at)
open TwistThetaPeriodizedFourierFold (mode)
open TwistThetaSqrtPiSnapshot (rootDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

private theorem sample_order (j U V x p : PTm n) :
    Γ ⊢[PRAAx] sample (j*V) U zero x p ≐
      ap2 TwistThetaOriginalGaussian.weightF p (TwistThetaOriginalGaussian.weightData (V*j) U x) := by
  refine Prf.eqTrans ?_ (sample_zero (V*j) U x p)
  ipra_congr (sample (var 0) (var 1) zero (var 2) (var 3) : PTm 4)
    with [mul_comm j V, .eqRefl U, .eqRefl x, .eqRefl p] using [subst_sample]

private theorem coefficient (t p r h q U V j N x L R : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (range : Γ ⊢[PRAAx] le V (L*U)) (small : Γ ⊢[PRAAx] le j N)
    (bound : Γ ⊢[PRAAx] bounded R (num 4) one)
    (root : Γ ⊢[PRAAx] le (charge t N V x L) (rootDenominator h))
    (snapshot : Γ ⊢[PRAAx] le (charge t N V x L) (unit h))
    (reference : Γ ⊢[PRAAx] le (charge t N V x L) (unit r))
    (pi : Γ ⊢[PRAAx] le (charge t N V x L) (unit q))
    (value : Γ ⊢[PRAAx] le (charge t N V x L) (unit p)) :
    let a := numerator h U
    let b := denominator h V
    let G := gaussian p ((two*piNumerator q)*j) (piDenominator q) (a*a) (b*b) (initialReference r (a*a) (b*b))
    Γ ⊢[PRAAx] distanceBounded (qmul R G) (qmul (fraction V U) (qmul R (sample (j*V) U zero x p)))
      (num 20) (scale t N L) := by
  intro a b G
  have hW : Γ ⊢[PRAAx] le one (scale t N L) := Common.one_le_succ _
  have base := gaussian_paid t p r h q U V j N x L hU hV range small root snapshot reference pi value
  have near := distance_mul_left_one hW bound
    (distance_congr (.eqRefl _) (qmul_congr (.eqRefl _) (sample_order j U V x p).eqSymm) (.eqRefl _) (.eqRefl _) base)
  exact distance_congr (.eqRefl _) (by ipra_gauss_eq) (by ipra_ring) (.eqRefl _) near

private theorem total_paid (t N L : PTm n) (hL : Γ ⊢[PRAAx] le one L) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le ((num 20+N*num 20)*unit t) (one*scale t N L) := by
  have h : Γ ⊢[PRAAx] le one ((L*L)*N) := by ipra_pos with [hL, hN]
  unfold scale
  ipra_le 1+𝔞 (unit t)*(20*sl hN+40*𝔞 N+80*𝔞 N*sl h+56*(𝔞 L)^3*(𝔞 N)^2)

theorem prefix_distance (t l p r h q F a U V N x L : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hl : Γ ⊢[PRAAx] le (phaseClock zero) l)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V) (hL : Γ ⊢[PRAAx] le one L)
    (range : Γ ⊢[PRAAx] le V (L*(F*U))) (hN : Γ ⊢[PRAAx] le one N)
    (root : Γ ⊢[PRAAx] le (charge t N V x L) (rootDenominator h))
    (snapshot : Γ ⊢[PRAAx] le (charge t N V x L) (unit h))
    (reference : Γ ⊢[PRAAx] le (charge t N V x L) (unit r))
    (pi : Γ ⊢[PRAAx] le (charge t N V x L) (unit q))
    (value : Γ ⊢[PRAAx] le (charge t N V x L) (unit p)) :
    let c := numerator h (F*U)*numerator h (F*U)
    let d := denominator h V*denominator h V
    let z := TwistThetaPeriodizedCofinalModels.data p (two*piNumerator q) (piDenominator q) c d (initialReference r c d)
    Γ ⊢[PRAAx] distanceBounded (modelPrefix l F a N z)
      (qmul (fraction V (F*U)) (kernel F l a N U V p x)) one (unit t) := by
  intro c d z
  let X := F*U
  let w := fraction V X
  let v := pairT a (data F l U V p x)
  let W := scale t N L
  let y := modelData l p r h q F a U V
  have hX := positive_product F U hF hU
  have hW : Γ ⊢[PRAAx] le one W := Common.one_le_succ _
  have pairs : Γ ⊢[PRAAx] distanceBounded (sum row N y) (sum (multiplyBody body) N (pairT w v)) (N*num 20) W := by
    apply qsum_distance_bounded _ _ _ _ _ _ _ hW
    ipra_enter [hi] with [hF, hl, hX, hV, range, root, snapshot, reference, pi, value] using
      [y, v, w, X, W, Syn.shift, subst_modelData, subst_data, subst_fraction, subst_pairT,
        TwistThetaOddReciprocalPayment.subst_scale, subst_charge, subst_rootDenominator,
        phaseClock, CharacterRootPhaseCutoffs.phasePrecisionFloor, unit]
    ipra_scope i sh Δ shifting [t, l, p, r, h, q, F, a, U, V, N, x, L]
    let X' := F'*U'
    let c' := numerator h' X'*numerator h' X'
    let d' := denominator h' V'*denominator h' V'
    let v' := pairT a' (data F' l' U' V' p' x')
    have left := row_at (Γ := Δ) l' p' F' a' (two*piNumerator q') (piDenominator q')
      c' d' (initialReference r' c' d') i
    have right := (multiply_body_at (Γ := Δ) body (fraction V' X') i v').eqTrans
      (qmul_congr (.eqRefl _) (body_at F' l' a' i U' V' p' x'))
    exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _)
      (coefficient t' p' r' h' q' X' V' (succ i) N' x' L' (phaseSum F' l' a' (succ i))
        hX hV range hi (phase_bound l' F' a' (succ i) hF hl) root snapshot reference pi value)
  let R := mode l F zero a
  have boundedR := bounded_radius_mono_same (le_refl one)
    (by ipra_le! : Γ ⊢[PRAAx] le two (num 4)) (mode_bound l F zero a hF hl)
  have initial := coefficient t p r h q X V zero N x L R hX hV range (zero_le N) boundedR
    root snapshot reference pi value
  have centerRead := (branch_at (Γ := Γ) TwistThetaPeriodizedCofinalModels.body true l F a z zero).eqTrans
    (qmul_congr (.eqRefl _) (model_at p (two*piNumerator q) (piDenominator q) c d (initialReference r c d) zero))
  have zeroSample : Γ ⊢[PRAAx] sample (zero*V) X zero x p ≐ sample zero X zero x p := by
    ipra_congr (sample (var 0) (var 1) zero (var 2) (var 3) : PTm 4)
      with [zero_mul V, .eqRefl X, .eqRefl x, .eqRefl p] using [subst_sample]
  have diagonal := distance_congr centerRead.eqSymm
    (qmul_congr (.eqRefl w) (qmul_congr (.eqRefl R) zeroSample)) (.eqRefl _) (.eqRefl _) initial
  have rest := distance_congr (.eqRefl _) (sum_multiply body w N v) (.eqRefl _) (.eqRefl _) pairs
  have total := qsum_distance_add_same hW diagonal rest
  refine distance_congr (.eqRefl _) ?_ (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ hW (unit_positive t) (total_paid t N L hL hN) total)
  unfold kernel center R v w X
  ipra_gauss_eq

#print axioms prefix_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaEvenReciprocalKernel
