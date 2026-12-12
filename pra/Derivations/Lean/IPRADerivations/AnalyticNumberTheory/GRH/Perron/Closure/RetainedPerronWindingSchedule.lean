import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronRationalWinding
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedSignedGaussianResidual

/-! Explicit degree and cofinal refinement bounds for the two prescribed
scalar Perron winding computations. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronWindingSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul qzero evaluate)
open GaussianRationalMetric (bounded distanceBounded qnegative)
open GaussianRationalSyntheticDivision (qone)
open GaussianCoefficientNameBounds (unit bounded_radius_mono_one)
open RetainedSignedGaussianResidual (integerCap integer_cap_bounded)
open RetainedRotatedPoleTolerance (minDegree minMesh)
open RetainedExteriorPoleTolerance (perimeterBound)
open RetainedPerronWindingGeometry (closingScale closingPole rightClosingPole)
open RetainedPerronTwoPoleWinding (poleRectangle closingCommonMesh closingHeightCap closingDenominatorCap
  left_closing_two_poles_wind)
open RetainedPerronExteriorWinding (rightCommonMesh rightHeightCap rightDenominatorCap
  right_closing_two_poles_no_wind)
open RetainedPerronRationalWinding (chartDilation chartDenominator chartLeft chartPole chartRefinement
  chartHeightCap chartDenominatorCap rational_left_winding rational_right_no_winding)
open CharacterMachinFullTurnName (fullTurnName)
open QuarticTaylorBudgets (strictBinaryLength)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def residueCap (C : PTm n) : PTm n :=
  integerCap (evaluate C qzero)+integerCap (qnegative (evaluate C (qnegative qone)))

private theorem residue_bounds (C : PTm n) :
    Γ ⊢[PRAAx] bounded (evaluate C qzero) (residueCap C) one ⋏
      bounded (qnegative (evaluate C (qnegative qone))) (residueCap C) one :=
  .andI (bounded_radius_mono_one (le_add_right _ _) (integer_cap_bounded _))
    (bounded_radius_mono_one (le_add_left _ _) (integer_cap_bounded _))

private def refinementFloor (H Q Rheight B T : PTm n) : PTm n :=
  let P := perimeterBound Rheight
  succ (minMesh (minDegree H Q P B T) P B T+num 36*B*T)

/-- Any refinement above this bound pays the two left-closing pole folds. -/
def leftRefinementFloor (C J M U Rheight T : PTm n) : PTm n :=
  refinementFloor (closingHeightCap J M U) (closingDenominatorCap J M U) Rheight (residueCap C) T

/-- Any refinement above this bound pays the two exterior pole folds. -/
def rightRefinementFloor (C J M U Rheight T : PTm n) : PTm n :=
  refinementFloor (rightHeightCap J M U) (rightDenominatorCap J M U) Rheight (residueCap C) T

def turnClock (C T : PTm n) : PTm n := strictBinaryLength (num 30*residueCap C*T)

private theorem refinement_payment (H Q Rheight B T F : PTm n)
    (hF : Γ ⊢[PRAAx] le (refinementFloor H Q Rheight B T) F) :
    let P := perimeterBound Rheight
    Γ ⊢[PRAAx] le one F ⋏ (le (minMesh (minDegree H Q P B T) P B T) F ⋏ le (num 36*B*T) F) := by
  intro P
  exact .andI (by ipra_le! with [hF] using [refinementFloor])
    (.andI (by ipra_le! with [hF] using [refinementFloor]) (by ipra_le! with [hF] using [refinementFloor]))

private theorem turn_payment (C T t : PTm n) (ht : Γ ⊢[PRAAx] le (turnClock C T) t) :
    Γ ⊢[PRAAx] le (num 30*residueCap C*T) (unit t) := by
  let B := num 30*residueCap C*T
  ipra_le! with [Common.le_add_monus B one,
    (GaussianRootSchedule.binary_length_correct (two+monus B (succ zero))).andE₁,
    pw_le_pw_exp Common.one_le_two ht] using [B, turnClock, strictBinaryLength, unit]

/-- Interior winding for the two exact residues, with explicit
cofinal refinement and full-turn phase clocks. -/
theorem left_winding_paid (C J M U Rheight F t z T : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (hU : Γ ⊢[PRAAx] le one U)
    (hbox : Γ ⊢[PRAAx] le U (closingScale M*Rheight)) (hT : Γ ⊢[PRAAx] le one T)
    (hf : Γ ⊢[PRAAx] le (leftRefinementFloor C J M U Rheight T) F)
    (ht : Γ ⊢[PRAAx] le (turnClock C T) t) :
    let S := closingScale M
    let A := closingCommonMesh J M U F
    let a := evaluate C qzero
    let b := qnegative (evaluate C (qnegative qone))
    Γ ⊢[PRAAx] distanceBounded
      (qadd (poleRectangle J (A*S) (A*S) (A*U) (closingPole J M U true) a)
        (poleRectangle J (A*S) (A*S) (A*U) (closingPole J M U false) b))
      (qmul (qadd a b) (ap2 fullTurnName t z)) (num 10) T := by
  let P := minDegree (closingHeightCap J M U) (closingDenominatorCap J M U)
    (perimeterBound Rheight) (residueCap C) T
  ipra_rcases refinement_payment _ _ _ _ _ _ hf as ⟨p1, p2, p3⟩
  ipra_rcases residue_bounds (Γ := Γ) C as ⟨c1, c2⟩
  exact left_closing_two_poles_wind C J M U Rheight F (residueCap C) one P t z T
    hM hU hbox p1 (le_refl one) hT c1 c2 (le_refl P) p2 p3 (turn_payment C T t ht)

/-- Exterior winding for the two exact residues at every refinement
above the computed floor. -/
theorem right_winding_paid (C J M U Rheight F T : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (hbox : Γ ⊢[PRAAx] le U (M*Rheight)) (hT : Γ ⊢[PRAAx] le one T)
    (hf : Γ ⊢[PRAAx] le (rightRefinementFloor C J M U Rheight T) F) :
    let A := rightCommonMesh J M U F
    let a := evaluate C qzero
    let b := qnegative (evaluate C (qnegative qone))
    Γ ⊢[PRAAx] distanceBounded
      (qadd (poleRectangle J (A*M) (A*(M+two)) (A*U) (rightClosingPole J M U true) a)
        (poleRectangle J (A*M) (A*(M+two)) (A*U) (rightClosingPole J M U false) b))
      qzero two T := by
  let P := minDegree (rightHeightCap J M U) (rightDenominatorCap J M U)
    (perimeterBound Rheight) (residueCap C) T
  ipra_rcases refinement_payment _ _ _ _ _ _ hf as ⟨p1, p2, _⟩
  ipra_rcases residue_bounds (Γ := Γ) C as ⟨c1, c2⟩
  exact right_closing_two_poles_no_wind C J M U Rheight F (residueCap C) one P T
    hM hbox p1 (le_refl one) hT c1 c2 (le_refl P) p2

/-- Refinement floor for either of the closures of the original rational mesh. -/
def rationalRefinementFloor (C J M S₀ U Rheight T : PTm n) (left : Bool) : PTm n :=
  refinementFloor (chartHeightCap J M S₀ U left) (chartDenominatorCap J M S₀ U left)
    Rheight (residueCap C) T

theorem subst_rationalRefinementFloor {m : ℕ} (σ : Fin n → PTm m)
    (C J M S₀ U Rheight T : PTm n) (left : Bool) :
    Syn.subst σ (rationalRefinementFloor C J M S₀ U Rheight T left) =
      rationalRefinementFloor (Syn.subst σ C) (Syn.subst σ J) (Syn.subst σ M) (Syn.subst σ S₀)
        (Syn.subst σ U) (Syn.subst σ Rheight) (Syn.subst σ T) left := by
  have pos (u : ZT n) : Syn.subst σ u.pos = (u.subst σ).pos := rfl
  have neg (u : ZT n) : Syn.subst σ u.neg = (u.subst σ).neg := rfl
  cases left <;> simp [rationalRefinementFloor,refinementFloor,chartHeightCap,chartDenominatorCap,
    chartPole,chartDenominator,chartDilation,RetainedPerronRationalWinding.chartPoleNumerator,
    RetainedPerronWindingGeometry.poleNumerator,closingScale,RetainedPerronTwoPoleWinding.poleHeightCap,RetainedPerronTwoPoleWinding.poleDenominatorCap,
    RetainedPoleStripGeometry.cap,RetainedInteriorRootSquare.realNegative,RetainedInteriorRootSquare.realPositive,
    RetainedInteriorRootSquare.imagNegative,RetainedInteriorRootSquare.imagPositive,pos,neg,
    ComplexLogarithmRemainder.subst_re,ComplexLogarithmRemainder.subst_im,
    RetainedHalfPlanePoleDisk.subst_contractionNumerator,residueCap,integerCap,perimeterBound,minDegree,minMesh]

private theorem chart_height_guard (M S₀ U Rheight : PTm n) (left : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hU : Γ ⊢[PRAAx] le U (S₀*Rheight)) :
    Γ ⊢[PRAAx] le U (chartDenominator M S₀ left*Rheight) := by
  cases left
  · change Γ ⊢[PRAAx] le U (S₀*M*Rheight)
    ipra_le! with [hU, hM]
  · change Γ ⊢[PRAAx] le U (S₀*(M+two)*Rheight)
    ipra_le! with [hU]

/-- Paid left winding at the original height U/S₀. The same cofinal mesh
can be refined further to meet the independent polynomial approximation. -/
theorem rational_left_winding_paid (C J M S₀ U Rheight F t z T : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hU : Γ ⊢[PRAAx] le one U)
    (hbox : Γ ⊢[PRAAx] le U (S₀*Rheight)) (hT : Γ ⊢[PRAAx] le one T)
    (hf : Γ ⊢[PRAAx] le (rationalRefinementFloor C J M S₀ U Rheight T true) F)
    (ht : Γ ⊢[PRAAx] le (turnClock C T) t) :
    let S := chartDenominator M S₀ true
    let L := chartLeft M S₀
    let A := chartRefinement J M S₀ U F true
    let a := evaluate C qzero
    let b := qnegative (evaluate C (qnegative qone))
    Γ ⊢[PRAAx] distanceBounded
      (qadd (poleRectangle J (A*S) (A*L) (A*U) (chartPole J M S₀ U true true) a)
        (poleRectangle J (A*S) (A*L) (A*U) (chartPole J M S₀ U true false) b))
      (qmul (qadd a b) (ap2 fullTurnName t z)) (num 10) T := by
  let P := minDegree (chartHeightCap J M S₀ U true) (chartDenominatorCap J M S₀ U true)
    (perimeterBound Rheight) (residueCap C) T
  ipra_rcases refinement_payment _ _ _ _ _ _ hf as ⟨p1, p2, p3⟩
  ipra_rcases residue_bounds (Γ := Γ) C as ⟨c1, c2⟩
  exact rational_left_winding C J M S₀ U Rheight F (residueCap C) one P t z T
    hM hS₀ hU (chart_height_guard M S₀ U Rheight true hM hbox) p1 (le_refl one) hT
    c1 c2 (le_refl P) p2 p3 (turn_payment C T t ht)

/-- Paid right winding at the same original rational height. -/
theorem rational_right_winding_paid (C J M S₀ U Rheight F T : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀)
    (hbox : Γ ⊢[PRAAx] le U (S₀*Rheight)) (hT : Γ ⊢[PRAAx] le one T)
    (hf : Γ ⊢[PRAAx] le (rationalRefinementFloor C J M S₀ U Rheight T false) F) :
    let S := chartDenominator M S₀ false
    let L := chartLeft M S₀
    let A := chartRefinement J M S₀ U F false
    let a := evaluate C qzero
    let b := qnegative (evaluate C (qnegative qone))
    Γ ⊢[PRAAx] distanceBounded
      (qadd (poleRectangle J (A*S) (A*L) (A*U) (chartPole J M S₀ U false true) a)
        (poleRectangle J (A*S) (A*L) (A*U) (chartPole J M S₀ U false false) b))
      qzero two T := by
  let P := minDegree (chartHeightCap J M S₀ U false) (chartDenominatorCap J M S₀ U false)
    (perimeterBound Rheight) (residueCap C) T
  ipra_rcases refinement_payment _ _ _ _ _ _ hf as ⟨p1, p2, _⟩
  ipra_rcases residue_bounds (Γ := Γ) C as ⟨c1, c2⟩
  exact rational_right_no_winding C J M S₀ U Rheight F (residueCap C) one P T
    hM hS₀ (chart_height_guard M S₀ U Rheight false hM hbox) p1 (le_refl one) hT
    c1 c2 (le_refl P) p2

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronWindingSchedule
