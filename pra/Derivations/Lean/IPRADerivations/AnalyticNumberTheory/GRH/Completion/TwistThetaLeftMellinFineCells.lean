import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaLeftMellinMajorant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRefinedPanelQuadrature
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaTailIntegrand
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule

/-! One computable power clock controls all complex left Mellin cells
on the exact detector refinement mesh. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaLeftMellinFineCells

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open GaussianCoefficientNameBounds (unit bounded_radius_mono)
open GaussianEulerIntegrandName (powerData powerF source)
open GaussianEuclideanDistanceName (fraction)
open GaussianExponentialRealPart (squarePrecision)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalSumMajorant (majorized)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RationalArithmetic (add)
open TwistThetaAmplitudes (unitAmplitudes)
open TwistThetaLeftMellinMajorant (original_cell_majorized)
open TwistThetaLeftMellinPowerNorm (halfReal)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaRefinedPanelQuadrature (fineValue fine_panel_geometry)
open TwistThetaTailIntegrand (theta_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def thetaRadius (T : PTm n) : PTm n := two*(T*T)
def powerPrecision (T H : PTm n) : PTm n := binaryLength (two*(thetaRadius T*thetaRadius T)*(H*H))

def fineCell (f : PTm 2) (i N prime U V R j p x z H T w B : PTm n) : PTm n :=
  let a := U*R+i
  let b := V*R
  let y := powerData w B a b
  let k := squarePrecision powerF (powerPrecision T H) y
  qmul (ap2 powerF k y) (thetaSum f N (succ prime) a b j p x z)

ipra_subst thetaRadius
ipra_subst powerPrecision [GaussianRootSchedule.subst_binaryLength]
ipra_subst fineCell [GaussianEulerIntegrandName.subst_powerData, GaussianExponentialRealPart.subst_squarePrecision,
  GaussianRationalHorner.subst_qmul, TwistThetaOriginalTruncation.subst_thetaSum]

/-- Every actual fine sample has positive time and the same uniform theta
radius. The complex Mellin parameter does not influence this bound. -/
theorem fine_cell_support (f : PTm 2) (i N prime K T panel R j p x z : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T)
    (hR : Γ ⊢[PRAAx] le one R) (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] le j one)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N x) :
    let U := K+panel
    let V := T*K
    let a := U*R+i
    let b := V*R
    Γ ⊢[PRAAx] le one a ⋏ (le one b ⋏ bounded (thetaSum f N (succ prime) a b j p x z) (thetaRadius T) one) := by
  intro U V a b
  let v := thetaSum f N (succ prime) a b j p x z
  let A := thetaRadius T
  have hU : Γ ⊢[PRAAx] le one U := le_trans hK (le_add_right K panel)
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos with [hK, hT] using [V]
  ipra_rcases (fine_panel_geometry i U V R hU hV hR hi) as ⟨ha, hb, _, _⟩
  have time : Γ ⊢[PRAAx] le b (T*a) :=
    le_congr (by dsimp only [b, V, U]; ipra_ring) (.eqRefl _)
      (mul_le_mul_left T (le_trans (mul_le_mul_right R (le_add_right K panel)) (le_add_right (U*R) i)))
  have scale : Γ ⊢[PRAAx] le ((two*(b*b))*one) (A*(a*a)) :=
    le_congr (by ipra_ring) (by dsimp only [A, thetaRadius]; ipra_ring)
      (mul_le_mul_left two (le_mul_mono time time))
  have cap : Γ ⊢[PRAAx] bounded v A one :=
    bounded_radius_mono _ _ _ _ _ (by ipra_pos with [ha]) (le_refl one) scale
      (theta_bound f N (succ prime) a b j p x z hN ha hb hj coef)
  exact .andI ha (.andI hb cap)

/-- The shared binary clock pays one squared root-rounding unit even after
multiplying by the uniform theta radius. -/
theorem fine_power_clock_paid (T H : PTm n) :
    Γ ⊢[PRAAx] le (two*(thetaRadius T*thetaRadius T)*(H*H)) (unit (powerPrecision T H)) :=
  (binary_length_correct (two*(thetaRadius T*thetaRadius T)*(H*H))).andE₁

/-- This comparison keeps the exact lower root and original theta
coefficient reads of the detector. It is independent of the choice of
refinement factor or finite coefficient cutoff. -/
theorem fine_cell_majorized (f : PTm 2) (i N prime K T panel R j p x z H w B : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T)
    (hR : Γ ⊢[PRAAx] le one R) (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] le j one)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N x)
    (hH : Γ ⊢[PRAAx] le one H) (hB : Γ ⊢[PRAAx] le one B) (half : Γ ⊢[PRAAx] halfReal w B) :
    let U := K+panel
    let V := T*K
    Γ ⊢[PRAAx] majorized (fineCell f i N prime U V R j p x z H T w B)
      (add (fineValue f i N prime U V R j p x z H) (fraction two H)) := by
  intro U V
  let a := U*R+i
  let b := V*R
  let v := thetaSum f N (succ prime) a b j p x z
  let A := thetaRadius T
  let k := powerPrecision T H
  ipra_rcases (fine_cell_support f i N prime K T panel R j p x z hN hK hT hR hi hj coef) as ⟨ha, hb, cap⟩
  have hs : Γ ⊢[PRAAx] source w B a b := .andI hB (.andI ha hb)
  have late := fine_power_clock_paid (Γ := Γ) T H
  have paid : Γ ⊢[PRAAx] le (two*(A*A)*(H*H)) ((one*one)*unit k) :=
    le_congr (.eqRefl _) (by ipra_ring) late
  exact original_cell_majorized v k w B a b A one H hs half (le_refl one) cap hH paid

#print axioms fine_cell_majorized

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaLeftMellinFineCells
