import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripBoundaryInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMaximum
import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianPolynomialRectangleMaximum
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.SpecializeTactic

/-! # The quantified boundary input of the finite rectangle maximum -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripCertifiedBoundary

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalHorner (evaluate)
open GaussianPolynomialAxialGrowth (score_upper_of_bounds)
open GaussianPolynomialRectangleMaximum (boundaryCaps interiorCaps)
open GaussianRationalMetric (bounded)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE transitive)
open TwistThetaStripDampedPolynomial (damped)
open TwistThetaStripExponentialSchedule (cutoff)
open TwistThetaStripNormalizationSchedule (stripHeight)
open TwistThetaStripBoundaryInputs (gridPoint boundaryRadius edgeInputsAt boundary_bound_at)
open TwistThetaStripGrid (origin width height denominator imaginaryNumerator node_bound)
open TwistThetaStripInteriorRecovery (commonHarmonicClock)
open TwistThetaStripMaximumSchedule (positionalWeight meshFloor dampedDegree)
open RectangularGridIndex (last edge column row)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst TwistThetaStripNormalizationSchedule.stripHeight [TwistThetaStripNormalizationSchedule.dampingDenominator]
ipra_subst TwistThetaStripDampedPolynomial.damped [TwistThetaStripDampedPolynomial.exponentPolynomial,
  TwistThetaStripDampedPolynomial.slope, TwistThetaStripDampedPolynomial.damping,
  TwistThetaStripDampedPolynomial.prefactor, TwistThetaStripNormalizationSchedule.slopeIndex,
  TwistThetaStripNormalizationSchedule.dampingDenominator]
ipra_subst TwistThetaStripExponentialSchedule.cutoff [TwistThetaStripNormalizationSchedule.exponentRadius,
  TwistThetaStripNormalizationSchedule.slopeIndex]
ipra_subst TwistThetaStripGrid.denominator
ipra_subst TwistThetaStripGrid.width
ipra_subst TwistThetaStripGrid.height
ipra_subst TwistThetaStripGrid.origin
ipra_subst TwistThetaStripInteriorRecovery.commonHarmonicClock [TwistThetaStripRightBoundary.harmonicClock,
  TwistThetaStripRightExponent.dyadicIndex, TwistThetaStripNormalizationSchedule.slopeIndex,
  TwistThetaStripInteriorRecovery.recoveredIndex, TwistThetaStripInteriorSchedule.gainIndex, quo]
ipra_subst TwistThetaStripMaximumSchedule.positionalWeight
ipra_subst TwistThetaStripBoundaryInputs.boundaryRadius
ipra_subst TwistThetaStripBoundaryInputs.edgeInputsAt [TwistThetaStripBoundaryInputs.gridPoint,
  TwistThetaStripHorizontalBoundary.horizontalCap]

def originalBoundaryInputs (P S k h b Mleft Mright : PTm n) : Fm PTm n :=
  .all
    (le (var 0) (last (width (Syn.shift b)) (height (stripHeight (Syn.shift S) (Syn.shift k) (Syn.shift h)) (Syn.shift b))) ⟶
      edgeInputsAt (Syn.shift P) (Syn.shift S) (Syn.shift k) (Syn.shift h) (Syn.shift b)
        (Syn.shift Mleft) (Syn.shift Mright) (var 0))

ipra_subst originalBoundaryInputs [Syn.subst_shift, Syn.shift_subst]

theorem inputs_at (P S k h b Mleft Mright i : PTm n)
    (hi : Γ ⊢[PRAAx] le i (last (width b) (height (stripHeight S k h) b)))
    (hs : Γ ⊢[PRAAx] originalBoundaryInputs P S k h b Mleft Mright) :
    Γ ⊢[PRAAx] edgeInputsAt P S k h b Mleft Mright i := by
  ipra_specialize hs at i as atNode
  exact atNode.impE hi

/-- The three undamped finite inputs provide the quantified score bound
for the same stored damped polynomial used by the maximum theorem. -/
theorem certified_boundary_caps (P N S k h p j b Mleft Mright : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hk : Γ ⊢[PRAAx] le one k) (hb : Γ ⊢[PRAAx] le one b)
    (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (hp : Γ ⊢[PRAAx] le (commonHarmonicClock S k) p)
    (hj : Γ ⊢[PRAAx] le (stripHeight S k h) j)
    (src : Γ ⊢[PRAAx] originalBoundaryInputs P S k h b Mleft Mright) :
    Γ ⊢[PRAAx] boundaryCaps (damped P N S k h p (cutoff S k h j)) (origin (stripHeight S k h))
      (denominator b) (width b) (height (stripHeight S k h) b) one (positionalWeight S k h)
      (natCode (positionalWeight S k h*(succ (boundaryRadius Mleft Mright)*succ (boundaryRadius Mleft Mright)))) := by
  ipra_enter [hi, hit] with [hS, hk, hb, hP, hp, hj, src]
  let sh (t : PTm n) := Syn.shift t
  let Y := stripHeight (sh S) (sh k) (sh h)
  let Δ := (edge (width (sh b)) (height Y (sh b)) (var 0) ≐ one) ::
    le (var 0) (last (width (sh b)) (height Y (sh b))) :: Γ.map Fm.shift
  let F := positionalWeight (sh S) (sh k) (sh h)
  let z := gridPoint Y (sh b) (var 0)
  let C := damped (sh P) (sh N) (sh S) (sh k) (sh h) (sh p) (cutoff (sh S) (sh k) (sh h) (sh j))
  let M := boundaryRadius (sh Mleft) (sh Mright)
  have inRange : Δ ⊢[PRAAx] le (var 0) (last (width (sh b)) (height Y (sh b))) := by
    simpa [Δ, sh, Y, Syn.shift] using hi
  have atEdge : Δ ⊢[PRAAx] edge (width (sh b)) (height Y (sh b)) (var 0) ≐ one := by
    simpa [Δ, sh, Y, Syn.shift, one] using hit
  have inputs : Δ ⊢[PRAAx] originalBoundaryInputs (sh P) (sh S) (sh k) (sh h) (sh b) (sh Mleft) (sh Mright) := by
    simpa [Δ, sh, Y, Syn.shift] using src
  have caps := inputs_at (sh P) (sh S) (sh k) (sh h) (sh b) (sh Mleft) (sh Mright) (var 0) inRange inputs
  have hClock : Δ ⊢[PRAAx] le (commonHarmonicClock (sh S) (sh k)) (sh p) := by
    simpa [Δ, sh, Y, Syn.shift] using hp
  have hTaylor : Δ ⊢[PRAAx] le Y (sh j) := by simpa [Δ, sh, Y, Syn.shift] using hj
  have degree : Δ ⊢[PRAAx] length (sh P) ≐ succ (sh N) := by simpa [Δ, sh, Y, Syn.shift] using hP
  have norm := boundary_bound_at (sh P) (sh N) (sh S) (sh k) (sh h) (sh p) (sh j) (sh b)
    (sh Mleft) (sh Mright) (var 0) hS hk hb degree hClock hTaylor inRange atEdge caps
  have disk := node_bound Y (sh b) (var 0) hb inRange
  have score := score_upper_of_bounds C z one F M (Y+two) norm disk
  have paid : Δ ⊢[PRAAx] le (F*(M*M)+one*((Y+two)*(Y+two))) (F*(succ M*succ M)) := by
    dsimp only [F, positionalWeight, Y]
    ipra_le!
  change Δ ⊢[PRAAx] rationalLE (GaussianPolynomialAxialGrowth.score C z one F) (natCode (F*(succ M*succ M)))
  exact transitive score (GaussianRationalSyntheticBounds.natCode_order _ _ paid)

/-- The finite undamped boundary estimates at the original grid nodes
suffice for the reciprocal-square estimate at the target node. -/
theorem recover_with_boundary_inputs (P N S k h p j b V U A B Mleft Mright i : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hS : Γ ⊢[PRAAx] le (pw two k) S)
    (hb : Γ ⊢[PRAAx] le (meshFloor (positionalWeight S k h) V A) b)
    (hU : Γ ⊢[PRAAx] le one U) (hB : Γ ⊢[PRAAx] le one B)
    (hp : Γ ⊢[PRAAx] le (commonHarmonicClock S k) p)
    (hj : Γ ⊢[PRAAx] le (stripHeight S k h) j)
    (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (hi : Γ ⊢[PRAAx] le i (last (width b) (height (stripHeight S k h) b)))
    (hx : Γ ⊢[PRAAx] le (num 9*denominator b) (k*column (width b) i))
    (hy : Γ ⊢[PRAAx] le (zabs (imaginaryNumerator (stripHeight S k h) b (row (width b) i)))
      (h*denominator b))
    (inside : Γ ⊢[PRAAx] interiorCaps (damped P N S k h p (cutoff S k h j)) (dampedDegree N S k h j)
      (origin (stripHeight S k h)) (denominator b) (width b) (height (stripHeight S k h) b) V U A B)
    (src : Γ ⊢[PRAAx] originalBoundaryInputs P S k h b Mleft Mright) :
    Γ ⊢[PRAAx] bounded (evaluate P (gridPoint (stripHeight S k h) b i))
      (num 4*succ (boundaryRadius Mleft Mright)) (pw two (num 20)*(S*S)) :=
  TwistThetaStripMaximum.recover_from_maximum P N S k h p j b V U A B (succ (boundaryRadius Mleft Mright)) i
    hk hS hb hU hB hp hj hP hi hx hy inside
    (certified_boundary_caps P N S k h p j b Mleft Mright (le_trans (pw_one_le Common.one_le_two k) hS)
      hk (le_trans (Common.one_le_succ _) hb) hP hp hj src)

#print axioms certified_boundary_caps
#print axioms recover_with_boundary_inputs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripCertifiedBoundary
