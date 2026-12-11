import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripGrid
import IPRADerivations.Analysis.Euler.PositiveAxis.LowerBounds.Powers.GaussianEulerLowerPowerCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaMellinAffinePower

/-! Read the shifted and unshifted powers at the same signed rational vertex
as the centered maximum-principle grid. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMollifierVertex

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq zabs_scale)
open ComplexLogarithmRemainder (code re normSq eval_re_code eval_im_code normSq_code scale oneCode)
open GaussianEulerIntegrandName (coefficient coefficient_represents)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalHorner (ofGaussian canonical_unique represents_congr ofGaussian_represents ofGaussian_canonical)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRootAlgebra (equal equal_of_values re_add im_add re_sub im_sub re_scale im_scale re_one im_one normSq_equal)
open TwistThetaMellinAffinePower (centered)
open TwistThetaStripExponentCoordinates (node)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def phaseNumerator (A D : PTm n) (B : ZT n) : PTm n :=
  code (ZT.ofNat (two*A)-ZT.ofNat D) (ZT.ofNat two*B)

def phaseDenominator (D : PTm n) : PTm n := two*D

ipra_subst phaseNumerator
ipra_subst phaseDenominator

private theorem shifted_geometry (A D : PTm n) (B : ZT n) :
    Γ ⊢[PRAAx] equal (shifted (phaseNumerator A D B) (phaseDenominator D))
      (code (ZT.ofNat (D+two*A)) (ZT.ofNat two*B)) := by
  apply equal_of_values <;>
    simp only [phaseNumerator,phaseDenominator,shifted,GaussianGammaEulerHeadLower.translated,
      re_add,im_add,re_scale,im_scale,re_one,im_one,eval_re_code,eval_im_code,ZT.toZ_ofNat,ZT.toZ_sub] <;>
    ipra_simps <;> ring

private theorem norm_growth (A D : PTm n) (B : ZT n) :
    Γ ⊢[PRAAx] normSq (shifted (phaseNumerator A D B) (phaseDenominator D)) ≐
      normSq (phaseNumerator A D B)+num 8*A*D := by
  have geom := normSq_equal (shifted_geometry (Γ := Γ) A D B)
  apply geom.eqTrans
  unfold phaseNumerator
  apply deriveNat
  simp only [Q.mk_add,map_add,ComplexLogarithmRemainder.normSq_eval,eval_re_code,eval_im_code,ZT.toZ_ofNat,ZT.toZ_sub]
  ipra_simps
  ring

private theorem shifted_disk (h A D : PTm n) (B : ZT n)
    (hA : Γ ⊢[PRAAx] le (two*A) (num 3*D)) (hB : Γ ⊢[PRAAx] le (zabs B) (h*D)) :
    Γ ⊢[PRAAx] ComplexLogarithmRemainder.bounded
      (shifted (phaseNumerator A D B) (phaseDenominator D)) ((h+two)*phaseDenominator D) := by
  let X := D+two*A
  let I := ZT.ofNat two*B
  let Y := zabs I
  let E := phaseDenominator D
  have reBound : Γ ⊢[PRAAx] le X (two*E) :=
    le_congr (.eqRefl _) (by unfold E phaseDenominator; ipra_ring) (add_le_add_left D hA)
  have imBound : Γ ⊢[PRAAx] le Y (h*E) :=
    le_congr (zabs_scale two B).eqSymm (by unfold E phaseDenominator; ipra_ring) (mul_le_mul_left two hB)
  have sumBound : Γ ⊢[PRAAx] le (X+Y) ((h+two)*E) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ reBound imBound)
  have squares : Γ ⊢[PRAAx] le (X*X+Y*Y) ((X+Y)*(X+Y)) :=
    le_of_eq_add (d := two*X*Y) (by ipra_ring)
  have read : Γ ⊢[PRAAx] normSq (code (ZT.ofNat X) I) ≐ X*X+Y*Y := by
    apply deriveNat
    rw [normSq_code]
    simp only [ZT.toZ_ofNat, Q.mk_add, Q.mk_mul, map_add, map_mul, pow_two]
    have abs := zabs_sq (Γ := Γ) I
    simp only [Q.mk_mul, map_mul] at abs
    rw [← abs]
  have actual := (normSq_equal (shifted_geometry (Γ := Γ) A D B)).eqTrans read
  exact le_congr actual.eqSymm (.eqRefl _) (le_trans squares (Common.mul_le_mul sumBound sumBound))

private theorem phase_coefficient (A D : PTm n) (B : ZT n)
    (hE : Γ ⊢[PRAAx] le one (phaseDenominator D)) :
    Γ ⊢[PRAAx] coefficient (shifted (phaseNumerator A D B) (phaseDenominator D)) (phaseDenominator D) ≐
      ofGaussian (phaseNumerator A D B) (phaseDenominator D) := by
  let w := phaseNumerator A D B
  let E := phaseDenominator D
  let z := shifted w E
  have repr := coefficient_represents z E hE
  have shiftBack : Γ ⊢[PRAAx] equal (GaussianRootAlgebra.sub z (scale E oneCode)) w := by
    apply equal_of_values <;>
      simp only [z, shifted, GaussianGammaEulerHeadLower.translated, re_sub, im_sub, re_add, im_add,
        re_scale, im_scale, re_one, im_one] <;> ipra_simps <;> ring
  exact canonical_unique _ _ w E (GaussianRationalMetric.qsub_canonical _ _) (ofGaussian_canonical _ _ hE) hE
    (represents_congr (.eqRefl _) shiftBack (.eqRefl _) repr) (ofGaussian_represents w E hE)

/-- At an actual strip vertex, the finite sampled upper and lower power
comparisons and the stored Taylor rows share one concrete native argument. -/
theorem vertex_guards (h A D : PTm n) (B : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hA : Γ ⊢[PRAAx] le (two*A) (num 3*D))
    (hB : Γ ⊢[PRAAx] le (zabs B) (h*D)) :
    let w := phaseNumerator A D B
    let E := phaseDenominator D
    let R := h+two
    Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source w R E ⋏
      (GaussianEulerLowerPowerCoefficients.source (shifted w E) R E two ⋏
        (zle (re w) (ZT.ofNat E) ⋏ bounded (coefficient (shifted w E) E) R one)) := by
  intro w E R
  have hE : Γ ⊢[PRAAx] le one E := by ipra_pos with [hD] using [E,phaseDenominator]
  have diskZ := shifted_disk h A D B hA hB
  have small : Γ ⊢[PRAAx] le (normSq w) (normSq (shifted w E)) :=
    le_congr (.eqRefl _) (norm_growth A D B).eqSymm (le_add_right _ _)
  have diskW : Γ ⊢[PRAAx] ComplexLogarithmRemainder.bounded w (R*E) := le_trans small diskZ
  have right : Γ ⊢[PRAAx] zle (re w) (ZT.ofNat E) := by
    apply zle_of_toZ (monus (num 3*D) (two*A))
    have paid := natEq (eq_add_of_le hA)
    simp only [w, E, phaseNumerator, phaseDenominator, eval_re_code, ZT.toZ_sub, ZT.toZ_ofNat]
    simp only [Q.mk_add,Q.mk_mul,map_add,map_mul] at paid
    ipra_simps
    linear_combination -paid
  have left : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.realLower (shifted w E) two E := by
    unfold GaussianEulerLowerPowerCoefficients.realLower
    apply zle_of_toZ (num 4*A)
    have equal := ZT.toZ_eq (shifted_geometry (Γ := Γ) A D B).andE₁
    simp only [w,E,phaseDenominator,eval_re_code,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_add,Q.mk_mul,map_add,map_mul] at equal ⊢
    ipra_simps
    linear_combination -2*equal
  have cap := bound_congr (phase_coefficient A D B hE).eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianGammaEulerHead.fraction_disk w R E hE diskW)
  exact .andI (.andI hE diskW) (.andI (.andI Common.one_le_two (.andI (.andI hE diskZ) left)) (.andI right cap))

/-- The actual polynomial query is exactly the centered strip point. -/
theorem vertex_centered_read (A D : PTm n) (B : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    let E := phaseDenominator D
    Γ ⊢[PRAAx] centered (shifted (phaseNumerator A D B) E) E ≐ node A B D := by
  intro E
  have hE : Γ ⊢[PRAAx] le one E := by ipra_pos with [hD] using [E,phaseDenominator]
  ipra_gauss_eq with [hD,hE] using [centered, node, E, phaseNumerator, phaseDenominator, shifted,
    GaussianGammaEulerHeadLower.translated]

/-- The literal indexed grid carries the same native argument and centered
query used by the strip polynomial. -/
theorem indexed_vertex (Y b i : PTm n)
    (hb : Γ ⊢[PRAAx] le one b)
    (hi : Γ ⊢[PRAAx] le i (RectangularGridIndex.last (TwistThetaStripGrid.width b) (TwistThetaStripGrid.height Y b))) :
    let D := TwistThetaStripGrid.denominator b
    let A := RectangularGridIndex.column (TwistThetaStripGrid.width b) i
    let B := TwistThetaStripGrid.imaginaryNumerator Y b (RectangularGridIndex.row (TwistThetaStripGrid.width b) i)
    let w := phaseNumerator A D B
    let E := phaseDenominator D
    let R := Y+two
    Γ ⊢[PRAAx] (GaussianEulerUpperPowerCoefficients.source w R E ⋏
      (GaussianEulerLowerPowerCoefficients.source (shifted w E) R E two ⋏
        (zle (re w) (ZT.ofNat E) ⋏ bounded (coefficient (shifted w E) E) R one))) ⋏
      (centered (shifted w E) E ≐ GaussianSquareGrid.node (TwistThetaStripGrid.origin Y) D
        (TwistThetaStripGrid.width b) i) := by
  intro D A B w E R
  have guard := TwistThetaStripGrid.indexed_domain Y b i hb hi
  exact .andI (vertex_guards Y A D B guard.andE₁ guard.andE₂.andE₁ guard.andE₂.andE₂)
    ((vertex_centered_read A D B guard.andE₁).eqTrans (TwistThetaStripGrid.indexed_read Y b i hb).eqSymm)

#print axioms vertex_guards
#print axioms vertex_centered_read
#print axioms indexed_vertex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMollifierVertex
