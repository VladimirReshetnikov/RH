import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGammaPiScale
import IPRADerivations.Analysis.Gamma.Names.Input.GaussianGammaHalfPlaneInputContinuity
import IPRADerivations.Core.OrderTactics

/-! The Gamma half-argument at the actual rational strip coordinates. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGammaStripChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq zabs_scale)
open ComplexLogarithmRemainder (code normSq normSq_code eval_re_code)
open GaussianRationalHorner (ofGaussian qmul)
open GaussianRationalLowerBounds (lower)
open TwistThetaGammaFloor (floorHeight gammaClock gammaSample)
open TwistThetaGammaPiScale (scaleDenominator scaleClock scaleSample mellin_factor_floor)
open TwistChoiceCount (gammaExponent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def radius (h : PTm n) : PTm n := h+two
def realNumerator (A D e : PTm n) : PTm n := D+two*A+two*(e*D)
def numerator (A D e : PTm n) (B : ZT n) : PTm n :=
  code (ZT.ofNat (realNumerator A D e)) (ZT.ofNat two*B)
def denominator (D : PTm n) : PTm n := num 4*D

def factorGammaClock (h A D e : PTm n) (B : ZT n) : PTm n :=
  gammaClock (numerator A D e B) (radius h) (denominator D) (num 4)
def factorScaleClock (h A D e : PTm n) (B : ZT n) : PTm n :=
  scaleClock (radius h) (ofGaussian (numerator A D e B) (denominator D))
def factorHeight (h : PTm n) : PTm n := floorHeight h (radius h) (scaleDenominator (radius h))
def factorSample (h A D e : PTm n) (B : ZT n) (p q : PTm n) : PTm n :=
  let z := numerator A D e B
  let r := radius h
  let b := denominator D
  qmul (gammaSample z r b (num 4) p) (scaleSample r (ofGaussian z b) q)

theorem factor_height_covers (h : PTm n) : Γ ⊢[PRAAx] le h (factorHeight h) := le_add_right _ _

/-- If `s=1/2+(A+iB)/D` is in the strip and `e` is a parity bit,
then `(s+e)/2` is in the native Gamma chart with real part at least `1/4`. -/
theorem gamma_source (h A D e : PTm n) (B : ZT n) (hD : Γ ⊢[PRAAx] le one D)
    (hA : Γ ⊢[PRAAx] le (two*A) (num 3*D)) (hB : Γ ⊢[PRAAx] le (zabs B) (h*D))
    (he : Γ ⊢[PRAAx] le e one) :
    Γ ⊢[PRAAx] GaussianGammaReciprocalInverse.source (numerator A D e B) (radius h) (denominator D) one (num 4) := by
  let X := realNumerator A D e
  let Y := ZT.ofNat two*B
  let W := zabs Y
  let z := numerator A D e B
  let R := radius h
  let E := denominator D
  have hr : Γ ⊢[PRAAx] le one R := by ipra_pos using [R, radius]
  have hE : Γ ⊢[PRAAx] le one E := by ipra_pos with [hD] using [E, denominator]
  have reCap : Γ ⊢[PRAAx] le X (two*E) := by
    unfold X E realNumerator denominator
    ipra_le! with [hA, he]
  have imRead : Γ ⊢[PRAAx] W ≐ two*zabs B := zabs_scale _ _
  have imCap : Γ ⊢[PRAAx] le W (h*E) :=
    le_trans (le_congr imRead.eqSymm (.eqRefl _) (mul_le_mul_left two hB)) (by unfold E denominator; ipra_le!)
  have total : Γ ⊢[PRAAx] le (X+W) (R*E) := le_congr (.eqRefl _) (by unfold R radius; ipra_ring)
    (add_le_add₂ reCap imCap)
  have normEq : Γ ⊢[PRAAx] normSq z ≐ X*X+W*W := by
    have abs := zabs_sq (Γ := Γ) Y
    unfold z numerator
    apply deriveNat
    rw [normSq_code]
    simp only [ZT.toZ_ofNat, Q.mk_add, Q.mk_mul, map_add, map_mul, pow_two] at abs ⊢
    change _ + ZT.toZ Γ Y * ZT.toZ Γ Y = _
    rw [← abs]
    simp only [X, W, zabs, LeanProofs.IPRA.Probability.Variance.ad, Q.mk_add, map_add]
  have square : Γ ⊢[PRAAx] le (X*X+W*W) ((X+W)*(X+W)) :=
    le_of_eq_add (d := two*X*W) (by ipra_ring)
  have disk : Γ ⊢[PRAAx] ComplexLogarithmRemainder.bounded z (R*E) := le_congr normEq.eqSymm (.eqRefl _)
    (le_trans square (Common.mul_le_mul total total))
  have gap : Γ ⊢[PRAAx] le E (num 4*X) := by unfold E X denominator realNumerator; ipra_le!
  have right : Γ ⊢[PRAAx] GaussianGammaRightHalfPlane.realMargin z E (num 4) := by
    unfold GaussianGammaRightHalfPlane.realMargin
    apply zle_of_toZ (monus (num 4*X) E)
    have paid := natEq (eq_add_of_le gap)
    unfold z numerator
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, eval_re_code]
    ipra_simps
    exact paid.symm
  exact GaussianGammaRightHalfPlane.original_right_half_plane_source z R E (num 4)
    (.andI hr (.andI hE disk)) (by ipra_pos) right

/-- The native Mellin factor on the strip has one common floor depending only on height. -/
theorem factor_at_strip (h A D e : PTm n) (B : ZT n) (p q : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hA : Γ ⊢[PRAAx] le (two*A) (num 3*D))
    (hB : Γ ⊢[PRAAx] le (zabs B) (h*D)) (he : Γ ⊢[PRAAx] le e one)
    (hp : Γ ⊢[PRAAx] le (factorGammaClock h A D e B) p)
    (hq : Γ ⊢[PRAAx] le (factorScaleClock h A D e B) q) :
    Γ ⊢[PRAAx] lower (factorSample h A D e B p q) one (pw two (gammaExponent (factorHeight h))) :=
  mellin_factor_floor (numerator A D e B) (radius h) (denominator D) one (num 4) p q h
    (gamma_source h A D e B hD hA hB he) hp hq

#print axioms gamma_source
#print axioms factor_at_strip

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGammaStripChart
