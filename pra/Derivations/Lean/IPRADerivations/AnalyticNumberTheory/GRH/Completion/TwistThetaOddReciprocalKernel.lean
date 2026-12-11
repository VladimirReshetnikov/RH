import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddModeDecay
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddReciprocalReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddReciprocalPayment

/-! Normalize the signed Fourier prefix on the original conductor.
The imaginary unit and two reciprocal scales factor out of the entire
literal dual kernel. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddReciprocalKernel

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFourierCofinalTransform (initialReference)
open GaussianFourierPhasePoint (point subst_point)
open GaussianNameArithmetic (product_distance)
open GaussianPositiveRationalLogarithm (fraction subst_fraction)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open QSumTactics (qsum_distance_bounded)
open RetainedCharacterDyadicRadius (phaseClock)
open TwistThetaFrozenGaussianMass (numerator denominator)
open TwistThetaGaussianSchedule (piNumerator piDenominator)
open TwistThetaNamedGaussianBilateral (subst_rootDenominator subst_numerator subst_denominator
  subst_piNumerator subst_piDenominator)
open TwistThetaOddModeDecay (row row_at phase_bound)
open TwistThetaOddModePairs (phaseData subst_phaseData)
open TwistThetaOddReciprocalPayment (scale charge subst_charge gaussian_paid slope_paid coefficient_paid)
open TwistThetaOddReciprocalReadback (slope_readback_named named_factor_bound)
open TwistThetaOddReciprocalSlope (slope_bound)
open TwistThetaOrdinaryDualKernel (body body_at kernel)
open TwistThetaPeriodizedCofinalModels (data subst_data subst_initialReference)
open TwistThetaSqrtPiSnapshot (rootDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factor (U V : PTm n) : PTm n :=
  qmul (point false one one) (qmul (fraction V U) (fraction V U))
ipra_subst factor [subst_point, subst_fraction]

def modelData (l p r h q F a U V : PTm n) : PTm n :=
  let c := numerator h (F*U)*numerator h (F*U)
  let d := denominator h V*denominator h V
  phaseData l F a (data p (two*piNumerator q) (piDenominator q) c d (initialReference r c d))
ipra_subst modelData [subst_numerator, subst_denominator, subst_phaseData, subst_data, subst_piNumerator,
  subst_piDenominator, subst_initialReference]

def kernelData (l p F a U V x : PTm n) : PTm n :=
  pairT (factor (F*U) V) (pairT a (TwistThetaOrdinaryDualKernel.data F l U V p x))
ipra_subst kernelData [subst_factor, TwistThetaOrdinaryDualKernel.subst_data, subst_pairT]

private theorem row_distance (t l p r h q F a U V i N x L : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hl : Γ ⊢[PRAAx] le (phaseClock zero) l)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (range : Γ ⊢[PRAAx] le V (L*(F*U))) (small : Γ ⊢[PRAAx] lt i N)
    (root : Γ ⊢[PRAAx] le (charge t N V x L) (rootDenominator h))
    (snapshot : Γ ⊢[PRAAx] le (charge t N V x L) (unit h))
    (reference : Γ ⊢[PRAAx] le (charge t N V x L) (unit r))
    (pi : Γ ⊢[PRAAx] le (charge t N V x L) (unit q))
    (value : Γ ⊢[PRAAx] le (charge t N V x L) (unit p)) :
    Γ ⊢[PRAAx] distanceBounded (inst2 row i (modelData l p r h q F a U V))
      (inst2 (multiplyBody body) i (kernelData l p F a U V x)) one (N*unit t) := by
  let X := F*U
  let j := succ i
  let c := numerator h X*numerator h X
  let d := denominator h V*denominator h V
  let s := factor X V
  let z := pairT a (TwistThetaOrdinaryDualKernel.data F l U V p x)
  have hN := le_trans (Common.one_le_succ i) small
  have hX := positive_product F U hF hU
  have hW : Γ ⊢[PRAAx] le one (scale t N L) := Common.one_le_succ _
  have model := gaussian_paid t p r h q X V j N x L hX hV range small root snapshot reference pi value
  have slope := slope_paid t h q X V j N x L hX range small root pi
  have product := product_distance _ _ _ _ _ _ _ _ _ hW model slope
    (slope_bound false h q X V j L hX range) (named_factor_bound p X V j x L hX range)
  have odd := distance_congr (qmul_commutative _ _)
    ((qmul_commutative _ _).eqTrans (slope_readback_named false p X V j x hX))
    (by ipra_ring : Γ ⊢[PRAAx] _ ≐ num 5*(num 4*((L*L)*j))+num 7*((L*L)*N)*(L*two))
    (.eqRefl _) product
  have phase := distance_mul_left_one hW (phase_bound l F a j hF hl) odd
  have paid := distance_radius_mono _ _ _ _ _ _ hW (positive_product _ _ hN (unit_positive t))
    (coefficient_paid t N L j small) phase
  have left := row_at (Γ := Γ) l p F a (two*piNumerator q) (piDenominator q) c d (initialReference r c d) i
  have right := (multiply_body_at (Γ := Γ) body s i z).eqTrans
    (qmul_congr (.eqRefl s) (body_at F l a i U V p x))
  exact distance_congr left.eqSymm (right.eqTrans (by unfold s factor; ipra_gauss_eq)).eqSymm
    (.eqRefl _) (.eqRefl _) paid

theorem prefix_distance (t l p r h q F a U V N x L : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hl : Γ ⊢[PRAAx] le (phaseClock zero) l)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (range : Γ ⊢[PRAAx] le V (L*(F*U))) (hN : Γ ⊢[PRAAx] le one N)
    (root : Γ ⊢[PRAAx] le (charge t N V x L) (rootDenominator h))
    (snapshot : Γ ⊢[PRAAx] le (charge t N V x L) (unit h))
    (reference : Γ ⊢[PRAAx] le (charge t N V x L) (unit r))
    (pi : Γ ⊢[PRAAx] le (charge t N V x L) (unit q))
    (value : Γ ⊢[PRAAx] le (charge t N V x L) (unit p)) :
    Γ ⊢[PRAAx] distanceBounded (sum row N (modelData l p r h q F a U V))
      (qmul (factor (F*U) V) (kernel F l a N U V p x)) one (unit t) := by
  have hD := positive_product (Γ := Γ) N (unit t) hN (unit_positive t)
  have whole : Γ ⊢[PRAAx] distanceBounded (sum row N (modelData l p r h q F a U V))
      (sum (multiplyBody body) N (kernelData l p F a U V x)) (N*one) (N*unit t) := by
    apply qsum_distance_bounded _ _ _ _ _ _ _ hD
    ipra_enter [hi] with [hF, hl, hU, hV, range, root, snapshot, reference, pi, value] using
      [Syn.shift, subst_modelData, subst_kernelData, subst_charge, subst_rootDenominator,
        phaseClock, CharacterRootPhaseCutoffs.phasePrecisionFloor, unit]
    ipra_scope i sh Δ shifting [t, l, p, r, h, q, F, a, U, V, N, x, L]
    exact row_distance t' l' p' r' h' q' F' a' U' V' i N' x' L'
      hF hl hU hV range hi root snapshot reference pi value
  have read := sum_multiply (Γ := Γ) body (factor (F*U) V) N
    (pairT a (TwistThetaOrdinaryDualKernel.data F l U V p x))
  exact distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ hD (unit_positive t)
      (le_congr (.eqRefl _) (by ipra_ring) (le_refl _)) whole)

#print axioms prefix_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddReciprocalKernel
