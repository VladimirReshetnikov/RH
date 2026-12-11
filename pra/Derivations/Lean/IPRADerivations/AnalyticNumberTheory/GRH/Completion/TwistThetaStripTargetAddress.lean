import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripInteriorCaps
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Core.OrderTactics

/-! Put a prescribed rational strip target on the computed finite rectangle mesh. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripTargetAddress

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open RectangularGridIndex (index last column row at_index)
open TwistThetaStripBoundaryInputs (gridPoint boundaryRadius)
open TwistThetaStripCertifiedBoundary (originalBoundaryInputs)
open TwistThetaStripExponentCoordinates (node)
open TwistThetaStripGrid (origin denominator width height imaginaryNumerator denominator_positive point_read)
open TwistThetaStripInteriorCaps (computedMeshFloor recover_at_refinement)
open TwistThetaStripInteriorRecovery (commonHarmonicClock)
open TwistThetaStripNormalizationSchedule (stripHeight dampingDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def targetRow (Y M D : PTm n) (B : ZT n) : PTm n :=
  monus (Y*denominator (M*D)+two*M*B.pos) (two*M*B.neg)

def targetIndex (Y M A D : PTm n) (B : ZT n) : PTm n :=
  index (width (M*D)) (two*M*A) (targetRow Y M D B)

private theorem offset_row (Y M D : PTm n) (B : ZT n)
    (hB : Γ ⊢[PRAAx] le (zabs B) (Y*D)) :
    Γ ⊢[PRAAx] le (targetRow Y M D B) (height Y (M*D)) ⋏
      ZT.eq (imaginaryNumerator Y (M*D) (targetRow Y M D B)) (ZT.ofNat (two*M)*B) := by
  let F := two*M
  let P := Y*denominator (M*D)
  have plus : Γ ⊢[PRAAx] le B.pos (B.neg+Y*D) := by
    refine le_trans (Common.le_add_monus _ _) (add_le_add₂ (le_refl _) (le_trans ?_ hB))
    exact le_add_right _ _
  have minus : Γ ⊢[PRAAx] le B.neg (B.pos+Y*D) := by
    refine le_trans (Common.le_add_monus _ _) (add_le_add₂ (le_refl _) (le_trans ?_ hB))
    exact le_add_left _ _
  have lower : Γ ⊢[PRAAx] le (F*B.neg) (P+F*B.pos) :=
    le_congr (.eqRefl _) (by unfold F P denominator; ipra_ring) (mul_le_mul_left F minus)
  have upper : Γ ⊢[PRAAx] le (P+F*B.pos) (F*B.neg+height Y (M*D)) :=
    le_congr (.eqRefl _) (by unfold F P height denominator; ipra_ring)
      (add_le_add₂ (le_refl P) (mul_le_mul_left F plus))
  refine .andI (Order.monus_le_of_le_add upper) ?_
  have e := natEq (eq_add_of_le lower)
  apply ZT.derive
  unfold imaginaryNumerator
  simp only [ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat]
  simp only [ZT.toZ]
  unfold P F at e
  unfold targetRow
  ipra_simps
  linear_combination -e

/-- Scaling the mesh by the target denominator gives its exact original
rational coordinate in the finite rectangle. -/
theorem target_address (Y M A D : PTm n) (B : ZT n)
    (hM : Γ ⊢[PRAAx] le one M) (hD : Γ ⊢[PRAAx] le one D)
    (hA : Γ ⊢[PRAAx] le (two*A) (num 3*D)) (hB : Γ ⊢[PRAAx] le (zabs B) (Y*D)) :
    let b := M*D
    let i := targetIndex Y M A D B
    Γ ⊢[PRAAx] le i (last (width b) (height Y b)) ⋏
      ((gridPoint Y b i ≐ node A B D) ⋏
        ((column (width b) i ≐ two*M*A) ⋏
          zabs (imaginaryNumerator Y b (row (width b) i)) ≐ two*M*zabs B)) := by
  intro b i
  let x := two*M*A
  let y := targetRow Y M D B
  have hb : Γ ⊢[PRAAx] le one b := Common.one_le_mul _ _ hM hD
  have H := offset_row Y M D B hB
  have hx : Γ ⊢[PRAAx] le x (width b) :=
    le_congr (by unfold x; ipra_ring) (by unfold width b; ipra_ring) (mul_le_mul_left M hA)
  have pos := at_index (width b) (height Y b) x y hx H.andE₁
  have point := (GaussianSquareGrid.coordinate_congr (origin Y) (denominator b) pos.andE₂.andE₁
    pos.andE₂.andE₂).eqTrans (point_read Y b x y hb)
  have exactPoint : Γ ⊢[PRAAx] node x (imaginaryNumerator Y b y) (denominator b) ≐ node A B D := by
    ipra_gauss_eq with [H.andE₂, denominator_positive b hb] using [node, x, b, denominator]
  have scaled : Γ ⊢[PRAAx] ZT.eq (imaginaryNumerator Y b (row (width b) i)) (ZT.ofNat (two*M)*B) := by
    apply ZT.derive
    simp only [imaginaryNumerator, ZT.toZ_sub, ZT.toZ_ofNat]
    have rowRead : Γ ⊢[PRAAx] row (width b) i ≐ y := pos.andE₂.andE₂
    rw [natEq rowRead]
    simpa only [imaginaryNumerator, ZT.toZ_sub, ZT.toZ_ofNat] using ZT.toZ_eq H.andE₂
  exact .andI pos.andE₁ (.andI (point.eqTrans exactPoint)
    (.andI pos.andE₂.andE₁ ((zabs_congr (ZT.toZ_eq scaled)).eqTrans (zabs_scale _ _))))

/-- The computed mesh admits any original signed rational target in the
required right-hand portion of the strip. -/
theorem recover_at_rational_target (P N S k h p j A D Mleft Mright : PTm n) (B : ZT n)
    (hk : Γ ⊢[PRAAx] le one k) (hS : Γ ⊢[PRAAx] le (pw two k) S)
    (hD : Γ ⊢[PRAAx] le one D) (hp : Γ ⊢[PRAAx] le (commonHarmonicClock S k) p)
    (hj : Γ ⊢[PRAAx] le (stripHeight S k h) j) (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (hA : Γ ⊢[PRAAx] le (two*A) (num 3*D)) (hRight : Γ ⊢[PRAAx] le (num 9*D) (k*A))
    (hB : Γ ⊢[PRAAx] le (zabs B) (h*D))
    (src : Γ ⊢[PRAAx] originalBoundaryInputs P S k h (computedMeshFloor P N S k h p j*D) Mleft Mright) :
    Γ ⊢[PRAAx] bounded (evaluate P (node A B D))
      (num 4*succ (boundaryRadius Mleft Mright)) (pw two (num 20)*(S*S)) := by
  let M := computedMeshFloor P N S k h p j
  let Y := stripHeight S k h
  let b := M*D
  let i := targetIndex Y M A D B
  have hM : Γ ⊢[PRAAx] le one M := Common.one_le_succ _
  have floor : Γ ⊢[PRAAx] le M b := le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left M hD)
  have T : Γ ⊢[PRAAx] le one (pw (pw S k) (num 5)) :=
    pw_one_le (pw_one_le (le_trans (pw_one_le Common.one_le_two k) hS) k) _
  have hY : Γ ⊢[PRAAx] le h Y := by
    unfold Y stripHeight dampingDenominator
    ipra_le! with [T]
  have addr := target_address Y M A D B hM hD hA (le_trans hB (mul_le_mul_right D hY))
  have x : Γ ⊢[PRAAx] le (num 9*denominator b) (k*column (width b) i) :=
    le_congr (by unfold b denominator; ipra_ring)
      ((by ipra_ring : Γ ⊢[PRAAx] (two*M)*(k*A) ≐ k*(two*M*A)).eqTrans
        (congrMul (.eqRefl k) addr.andE₂.andE₂.andE₁.eqSymm)) (mul_le_mul_left (two*M) hRight)
  have y : Γ ⊢[PRAAx] le (zabs (imaginaryNumerator Y b (row (width b) i))) (h*denominator b) :=
    le_congr addr.andE₂.andE₂.andE₂.eqSymm (by unfold b denominator; ipra_ring) (mul_le_mul_left (two*M) hB)
  have cap := recover_at_refinement P N S k h p j b Mleft Mright i hk hS floor hp hj hP addr.andE₁ x y src
  exact GaussianRationalReciprocal.bound_congr
    (GaussianRationalTranslation.evaluate_congr (.eqRefl P) addr.andE₂.andE₁) (.eqRefl _) (.eqRefl _) cap

#print axioms target_address
#print axioms recover_at_rational_target

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripTargetAddress
