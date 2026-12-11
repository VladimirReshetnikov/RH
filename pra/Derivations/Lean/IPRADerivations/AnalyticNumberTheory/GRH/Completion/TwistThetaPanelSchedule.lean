import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPanelIntegrand
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaTruncationGrid
import IPRADerivations.Foundations.DyadicGain

/-! A concrete mesh and independent observation clocks pay the
reciprocal-time integrand error uniformly on each detector panel. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPanelSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianEuclideanDistanceName (fraction fraction_represents fraction_order)
open GaussianNamedSmallPerturbationTransport (budgetDenominator denominator_positive)
open GaussianRationalL1 (nonnegative_of_representation)
open GaussianRationalSyntheticBounds (add_monotone)
open GaussianRationalFiniteSum (sum_canonical)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (add multiply multiply_monotone)
open RationalConvexClockRescale (fraction_rescale)
open RationalNonnegativePowers (fraction_congr fraction_multiply)
open RationalSquareRootBounds (square)
open TwistThetaAmplitudes (unitAmplitudes)
open TwistThetaDetectorPanelMass (add_fraction_same)
open TwistThetaGaussianShiftIdentity (piBound)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaPanelIntegrand (original_panel_integrand_upper)
open TwistThetaPanelVariation (smallPanel rowNumerator)
open TwistThetaTruncationAtNode (lowerSample)
open TwistThetaTruncationGrid (rootScale)
open TwistThetaWeightedNormVariation (weightedNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slope (N x : PTm n) : PTm n := N*(N+num 1536*N*N*N*piBound x)
def mesh (N J x : PTm n) : PTm n := num 4*J*slope N x
def precision (N J : PTm n) : PTm n := num 64*N*N*J

theorem precision_paid (N J p : PTm n) (h : Γ ⊢[PRAAx] le (precision N J) p) :
    Γ ⊢[PRAAx] le (precision N J) (unit p) :=
  le_trans h (le_trans (le_succ_self p) (LeanProofs.IPRA.Foundations.DyadicGain.amplitude_reserve p))

theorem mesh_small (N J W V x : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hJ : Γ ⊢[PRAAx] le one J)
    (width : Γ ⊢[PRAAx] le (mesh N J x*W) V) : Γ ⊢[PRAAx] smallPanel N W V x := by
  unfold smallPanel
  apply le_trans _ width
  have hNN : Γ ⊢[PRAAx] le one (N*N) := by ipra_pos with [hN]
  have enough : Γ ⊢[PRAAx] le (num 32) (num 6144*J*(N*N)) := by ipra_le! with [hJ, hNN]
  have main := (mul_le_mul_right (N*N*W*piBound x) enough)
  exact le_trans (le_congr (by ipra_ring) (.eqRefl _) main)
    (le_congr (.eqRefl _) (by unfold mesh slope; ipra_ring)
      (le_add_right (num 6144*J*(N*N)*(N*N*W*piBound x)) (num 4*J*N*N*W)))

/-- Pay every component of the finite Gaussian variation budget at
any precision and panel width meeting the explicit schedule. -/
theorem variation_paid (N J W V x p q : PTm n) (hJ : Γ ⊢[PRAAx] le one J)
    (hV : Γ ⊢[PRAAx] le one V) (width : Γ ⊢[PRAAx] le (mesh N J x*W) V)
    (clockP : Γ ⊢[PRAAx] le (precision N J) p) (clockQ : Γ ⊢[PRAAx] le (precision N J) q) :
    Γ ⊢[PRAAx] rationalLE (fraction (N*rowNumerator N W V x p q) (budgetDenominator p q (V*V)))
      (fraction one J) := by
  let P := unit p
  let Q := unit q
  let C := N*rowNumerator N W V x p q
  let D := budgetDenominator p q (V*V)
  have hVV : Γ ⊢[PRAAx] le one (V*V) := by ipra_pos with [hV]
  have hD := denominator_positive p q (V*V) hVV
  have payWidth := mul_le_mul_right (V*P*Q) width
  have payP := mul_le_mul_right (V*V*Q) (precision_paid N J p clockP)
  have payQ := mul_le_mul_right (V*V*P) (precision_paid N J q clockQ)
  have pay := add_le_add₂ payWidth (add_le_add₂ payP payQ)
  have atMost : Γ ⊢[PRAAx] le (num 4*(J*C)) (num 3*D) :=
    le_congr (by dsimp only [mesh, slope, precision, C, P, Q, rowNumerator]; ipra_ring)
      (by dsimp only [D, P, Q, budgetDenominator]; ipra_ring) pay
  have widen : Γ ⊢[PRAAx] le (num 3*D) (num 4*(one*D)) := by ipra_le!
  exact fraction_order C D one J hD hJ (Common.mul_cancel_le (by ipra_pos) (le_trans atMost widen))

/-- The reciprocal-time modulus spends the same budget on the
finite theta variation and the left norm observation. -/
theorem integrand_error_paid (T e : PTm n) (hT : Γ ⊢[PRAAx] le one T)
    (paid : Γ ⊢[PRAAx] rationalLE e (fraction one (rootScale T))) :
    Γ ⊢[PRAAx] rationalLE (multiply (fraction T one) (add e (fraction one (rootScale T))))
      (fraction one (num 2048)) := by
  let H := rootScale T
  let δ := fraction one H
  let scale := fraction T one
  have hH : Γ ⊢[PRAAx] le one H := by ipra_pos with [hT] using [H, rootScale]
  have sign := nonnegative_of_representation (Γ := Γ) scale T one (le_refl one) (fraction_represents T one (le_refl one))
  have times := multiply_monotone scale _ _ sign (add_monotone e δ δ δ paid (reflexive δ))
  have double := add_fraction_same one one H hH
  have atMost := (RationalAlgebra.multiply_congr (.eqRefl scale) double).eqTrans
    (fraction_multiply T one (one+one) H (le_refl one) hH)
  have read : Γ ⊢[PRAAx] fraction (T*(one+one)) (one*H) ≐
      fraction (one*(num 2*T)) (num 2048*(num 2*T)) :=
    fraction_congr (by ipra_ring) (by dsimp only [H, rootScale]; ipra_ring)
  exact rationalLE_congr (.eqRefl _) (atMost.eqTrans (read.eqTrans
    (fraction_rescale one (num 2048) (num 2*T) (by ipra_pos) (by ipra_pos with [hT])))) times

/-- The schedule gives absolute error at most `1/2048` per series per
unit of integration length. The same choice of square-root scale is
used by the detector's cutoff theorem. -/
theorem scheduled_integrand_upper (f : PTm 2) (N i U W V T j p q x z r : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V) (hT : Γ ⊢[PRAAx] le one T)
    (floor : Γ ⊢[PRAAx] le V (T*U)) (hj : Γ ⊢[PRAAx] le j one)
    (high : Γ ⊢[PRAAx] le (U+W) (num 16*V))
    (width : Γ ⊢[PRAAx] le (mesh N (rootScale T) z*W) V)
    (clockP : Γ ⊢[PRAAx] le (precision N (rootScale T)) p)
    (clockQ : Γ ⊢[PRAAx] le (precision N (rootScale T)) q)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N x)
    (witness : Γ ⊢[PRAAx] rationalLE (square r)
      (weightedNorm (thetaSum f N (succ i) (U+W) V j p x z) V (U+W))) :
    Γ ⊢[PRAAx] rationalLE r
      (add (multiply (lowerSample f N i U V j q x z (rootScale T)) (fraction V U)) (fraction one (num 2048))) := by
  let H := rootScale T
  let fixed := multiply (lowerSample f N i U V j q x z H) (fraction V U)
  have hH : Γ ⊢[PRAAx] le one H := by ipra_pos with [hT] using [H, rootScale]
  have before := original_panel_integrand_upper f N i U W V T j p q x z H r hN hV hT hH floor hj
    high (mesh_small N H W V z hN hH width) coef witness
  exact transitive before (add_monotone fixed fixed _ _ (reflexive fixed)
    (integrand_error_paid T _ hT (variation_paid N H W V z p q hH hV width clockP clockQ)))

#print axioms variation_paid
#print axioms scheduled_integrand_upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPanelSchedule
