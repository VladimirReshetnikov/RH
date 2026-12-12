import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianGridRadialProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianRadialFactor
import IPRADerivations.Analysis.Euler.Integration.Decay.Increments.GaussianEulerDecayIncrement

/-! The actual quadrature has one observation clock per axis. Its
unweighted product agrees with the radial Gaussian, with a finite
precision allowance depending only on the dimension and paid clock. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianGridRadialReference

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerIntegrandName (decayF decayData decayPoint)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianGammaFiniteApproximantName (exponential_input exponentialInputData)
open GaussianNameRingLaws (three)
open GaussianNameEquivalence (crossEquivalent cross_data_congr cross_at cross_symm point_at)
open GaussianNamedFiniteProduct (sample rowBoundsAt rowDistance amplification)
open GaussianNamedFiniteProductFamily (rowF radius)
open GaussianNamedFiniteProductName (clock clock_later)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_two_errors distance_triangle_same)
open GaussianRationalReciprocal (bound_congr)
open TerminalSchurGaussianGridRadialProduct (axisF)
open TerminalSchurGaussianGridRadialRows (decaySample clock_floor)
open TerminalSchurGaussianSignedNodes (step left numerator denominator axisSquare axisSquareBody)
open TerminalSchurGaussianRadialFactor (axisDataBody coordinateProductF coordinateProductData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def radialDenominator (E d z : PTm n) := d*(denominator E z*denominator E z)
def scaledAxisBody : PTm 2 := fstT (var 1)*axisSquare (var 0) (sndT (var 1))
def radialData (D E c d z : PTm n) :=
  decayData (c*ap2 (sumF axisSquareBody) D z) (radialDenominator E d z)
def refData (E c d z : PTm n) := TerminalSchurGaussianRadialFactor.base (radialDenominator E d z) (pairT c z)
abbrev refF : PR 3 := rowF decayF (axisDataBody scaledAxisBody)
ipra_subst radialDenominator
ipra_subst refData

private theorem scaled_at (c i z : PTm n) :
    Γ ⊢[PRAAx] inst2 scaledAxisBody i (pairT c z) ≐ c*axisSquare i z := by
  simp only [scaledAxisBody,inst2,PTm.subst_mul,TerminalSchurGaussianSignedNodes.subst_axisSquare,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  refine congrMul (fst_pair _ _) ?_
  ipra_congr (axisSquare (var 0) (var 1) : PTm 2) with [.eqRefl i,snd_pair c z]

private theorem scaled_sum (c D z : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF scaledAxisBody) D (pairT c z) ≐ c*ap2 (sumF axisSquareBody) D z := by
  refine sum_scale_bounded scaledAxisBody axisSquareBody D c z (pairT c z) ?_
  ipra_enter [_inside]
  let x := Syn.shift z
  let y := Syn.shift c
  let i : PTm (n+1) := var 0
  let Δ := lt i (Syn.shift D) :: Γ.map Fm.shift
  change Δ ⊢[PRAAx] inst2 scaledAxisBody i (pairT y x) ≐ y*inst2 axisSquareBody i x
  have row : inst2 axisSquareBody i x = axisSquare i x := by simp [axisSquareBody,inst2]
  rw [row]
  exact scaled_at y i x

private theorem radial_denominator_positive (E d z : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (hd : Γ ⊢[PRAAx] le one d) (hM : Γ ⊢[PRAAx] le one (step z)) :
    Γ ⊢[PRAAx] le one (radialDenominator E d z) := by
  have h := Common.one_le_mul E (step z) hE hM
  exact Common.one_le_mul d _ hd (Common.one_le_mul (denominator E z) _ h h)

theorem radial_cross (D E c d z : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (hd : Γ ⊢[PRAAx] le one d) (hM : Γ ⊢[PRAAx] le one (step z)) :
    Γ ⊢[PRAAx] crossEquivalent decayF (GaussianNamedFiniteProductName.nameF refF) (radialData D E c d z)
      (GaussianNamedFiniteProductFamily.productData decayF (axisDataBody scaledAxisBody) D (refData E c d z)) := by
  let B := radialDenominator E d z
  have e : Γ ⊢[PRAAx] decayData (ap2 (sumF scaledAxisBody) D (pairT c z)) B ≐ radialData D E c d z := by
    unfold radialData
    have num := scaled_sum (Γ := Γ) c D z
    ipra_congr (decayData (var 0) (var 1) : PTm 2) with [num,.eqRefl B]
      using [GaussianEulerIntegrandName.decayData,exponentialInputData,GaussianNameBounds.subst_U]
  exact cross_data_congr _ _ _ _ _ _ e (.eqRefl _)
    (TerminalSchurGaussianRadialFactor.cross scaledAxisBody D B (pairT c z) (radial_denominator_positive E d z hE hd hM))

private theorem ref_at (q i E c d z : PTm n) :
    Γ ⊢[PRAAx] ap3 refF q i (refData E c d z) ≐
      ap2 decayF q (decayData (c*axisSquare i z) (radialDenominator E d z)) := by
  let B := radialDenominator E d z
  have num := scaled_at (Γ := Γ) c i z
  have eq : Γ ⊢[PRAAx] decayData (inst2 scaledAxisBody i (pairT c z)) B ≐ decayData (c*axisSquare i z) B := by
    ipra_congr (decayData (var 0) (var 1) : PTm 2) with [num,.eqRefl B]
      using [GaussianEulerIntegrandName.decayData,exponentialInputData,GaussianNameBounds.subst_U]
  exact (GaussianNamedFiniteProductFamily.row_at decayF _ q i _).eqTrans
    (congrAp2 decayF (.eqRefl _) ((TerminalSchurGaussianRadialFactor.axis_data_at scaledAxisBody i B (pairT c z)).eqTrans eq))

private theorem row_bound (i E c d z p : PTm n) (ha : Γ ⊢[PRAAx] le one (left z))
    (hM : Γ ⊢[PRAAx] le one (step z)) (hE : Γ ⊢[PRAAx] le one E)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] bounded (ap2 decayF p (decayData (c*axisSquare i z) (radialDenominator E d z))) three one := by
  have a := Common.one_le_mul _ _ ha hM
  have v : Γ ⊢[PRAAx] le one (numerator i z) := le_trans a (le_add_right _ _)
  have cv := Common.one_le_mul c (axisSquare i z) hc (Common.one_le_mul _ _ v v)
  exact GaussianEulerDecayIncrement.decay_observation_uniform_bound _ _ p cv (radial_denominator_positive _ _ _ hE hd hM)

theorem row_distance (p q k i E c d z : PTm n) (hp : Γ ⊢[PRAAx] le k p) (hq : Γ ⊢[PRAAx] le k q) :
    Γ ⊢[PRAAx] distanceBounded (ap3 axisF p i (TerminalSchurGaussianGridRadialProduct.data E c d z))
      (ap3 refF q i (refData E c d z)) two (unit k) := by
  let a := c*axisSquare i z
  let b := radialDenominator E d z
  let v := decayPoint a b
  let r := GaussianEvenMomentIntegrand.clock p zero (numerator i z) (denominator E z) c d
  have he := le_trans hp (clock_floor (Γ := Γ) p (numerator i z) (denominator E z) c d)
  have reg := GaussianRadiusExponentialName.name_regular (Γ := Γ) constantF _ _
    (exponential_input constantF v (constant_regular v))
  have direct := point_at decayF (decayData a b) r q reg
  have hx := distance_two_errors _ _ _ _ _ (unit_positive r) (unit_positive q) (unit_positive k)
    (GaussianExponentialReference.unit_monotone he) (GaussianExponentialReference.unit_monotone hq) direct
  exact distance_congr (TerminalSchurGaussianGridRadialProduct.axis_at p i E c d z).eqSymm
    (ref_at q i E c d z).eqSymm (.eqRefl _) (.eqRefl _) hx

theorem raw_bounds (D E c d z p : PTm n) (ha : Γ ⊢[PRAAx] le one (left z))
    (hM : Γ ⊢[PRAAx] le one (step z)) (hE : Γ ⊢[PRAAx] le one E)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] rowBoundsAt axisF p D three (TerminalSchurGaussianGridRadialProduct.data E c d z) := by
  unfold rowBoundsAt
  ipra_enter [_inside] with [ha,hM,hE,hc,hd] using [TerminalSchurGaussianGridRadialProduct.subst_data,
    TerminalSchurGaussianSignedNodes.subst_step,TerminalSchurGaussianSignedNodes.subst_left,three]
  let sh (u : PTm n) := Syn.shift u
  let j : PTm (n+1) := var 0
  have raw := row_bound j (sh E) (sh c) (sh d) (sh z)
    (GaussianEvenMomentIntegrand.clock (sh p) zero (numerator j (sh z)) (denominator (sh E) (sh z)) (sh c) (sh d)) ha hM hE hc hd
  exact bound_congr (TerminalSchurGaussianGridRadialProduct.axis_at (sh p) j (sh E) (sh c) (sh d) (sh z)).eqSymm
    (.eqRefl _) (.eqRefl _) raw

theorem ref_bounds (D E c d z q : PTm n) (ha : Γ ⊢[PRAAx] le one (left z))
    (hM : Γ ⊢[PRAAx] le one (step z)) (hE : Γ ⊢[PRAAx] le one E)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] rowBoundsAt refF q D three (refData E c d z) := by
  unfold rowBoundsAt
  ipra_enter [_inside] with [ha,hM,hE,hc,hd] using [subst_refData,
    TerminalSchurGaussianSignedNodes.subst_step,TerminalSchurGaussianSignedNodes.subst_left,three]
  let sh (u : PTm n) := Syn.shift u
  let j : PTm (n+1) := var 0
  exact bound_congr (ref_at (sh q) j (sh E) (sh c) (sh d) (sh z)).eqSymm
    (.eqRefl _) (.eqRefl _) (row_bound j (sh E) (sh c) (sh d) (sh z) (sh q) ha hM hE hc hd)

theorem rows_distance (p q k D E c d z : PTm n) (hp : Γ ⊢[PRAAx] le k p) (hq : Γ ⊢[PRAAx] le k q) :
    Γ ⊢[PRAAx] rowDistance axisF refF p q D two (unit k)
      (TerminalSchurGaussianGridRadialProduct.data E c d z) (refData E c d z) := by
  unfold rowDistance
  ipra_enter [_inside] with [hp,hq] using [subst_refData,TerminalSchurGaussianGridRadialProduct.subst_data]
  exact row_distance (Syn.shift p) (Syn.shift q) (Syn.shift k) (var 0)
    (Syn.shift E) (Syn.shift c) (Syn.shift d) (Syn.shift z) hp hq

#print axioms radial_cross
#print axioms row_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianGridRadialReference
