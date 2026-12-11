import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryBoundaryClosure
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedBoundaryClosure
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedStripBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedStripRightInput

/-! The accepted detector candidate gives all three boundary inputs
and the small residual at the original rational report vertex. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedReportTarget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GeneratedExponentTables (count subst_count)
open RetainedPrimitivePacket (conductor subst_conductor)
open TwistChoiceSelection (parameters)
open TwistThetaOrdinaryBoundaryClosure (subst_selectorData)
open TwistThetaOrdinaryStripResidual (degree)
open TwistThetaOrdinaryUniformRight (storedDegree)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaRetainedBoundaryClosure (target_of_boundary)
open TwistThetaRetainedCompactSchedule (detectorBits subst_detectorBits)
open TwistThetaRetainedLeftPrefix (time_floor)
open TwistThetaRetainedStoredResidual (storedResidual)
open TwistThetaRetainedStoredSubstitution (subst_storedResidual)
open TwistThetaRetainedStripBounds (residual_bounds)
open TwistThetaRetainedStripRightInput (right_input_of_unmarked)
open TwistThetaStripBoundaryInputs (edgeInputsAt boundaryRadius)
open TwistThetaStripCertifiedBoundary (originalBoundaryInputs)
open TwistThetaStripExponentCoordinates (node)
open TwistThetaStripGrid (width height)
open TwistThetaStripInteriorCaps (computedMeshFloor)
open TwistThetaStripInteriorRecovery (commonHarmonicClock)
open TwistThetaStripNormalizationSchedule (stripHeight)
open TwistThetaWidthRefinedScores (widthPrecision subst_widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem boundary_of_unmarked (d Q o a g W s p₀ z h b : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] le two (Q*W))
    (hg : Γ ⊢[PRAAx] le one g) (scheduled : Γ ⊢[PRAAx] le (TwistChoiceCount.width Q g h) W)
    (hd : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (class7 : Γ ⊢[PRAAx] rem (succ d) (num 8) ≐ num 7)
    (cop : Γ ⊢[PRAAx] gcd (conductor Q o) (succ d) ≐ one)
    (small : Γ ⊢[PRAAx] le (conductor Q o*succ d) (pw (Q*W) (two*g)))
    (hb : Γ ⊢[PRAAx] le one b) (bits : Γ ⊢[PRAAx] le (detectorBits (pw (Q*W) g)) s)
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision Q g W) p₀)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters Q a (selectorData Q g W s p₀ z)) ≐ zero) :
    let Y := stripHeight (Q*W) g h
    let t := pw (Q*W) g
    let C := (Q*W)*(Q*W)+num 3
    Γ ⊢[PRAAx] originalBoundaryInputs (storedResidual d Q o s t z Y C) (Q*W) g h b (num 33) (num 26) := by
  intro Y t C
  have large : Γ ⊢[PRAAx] le (num 48) t := le_trans (by ipra_le!) (time_floor Q g W h hQ hg scheduled)
  have copShift : Γ.map Fm.shift ⊢[PRAAx] gcd (conductor (Syn.shift Q) (Syn.shift o)) (succ (Syn.shift d)) ≐ one := by
    simpa only [Syn.shift, subst_conductor, PTm.subst_succ] using Gcd.shift_coprime cop
  unfold originalBoundaryInputs
  ipra_enter [hi] with [hQ,ho,hW,size,hg,scheduled,hd,odd,class7,small,hb,bits,clock₀,off,large]
    using [Y,t,C,subst_count,subst_storedResidual,subst_selectorData,subst_widthPrecision,
      subst_detectorBits,subst_inst2,subst_conductor,TwistThetaOrdinaryBoundaryClosure.subst_width,
      AnalyticNumberTheory.Fermat.subst_prime,par,rem,pw,subst_ap2]
  ipra_scope i sh Δ shifting [d,Q,o,a,g,W,s,p₀,z,h,b]
  have bounds := residual_bounds d' Q' o' a' g' W' s' p₀' z' h' b' i
    hQ ho hW size hg scheduled hd odd class7 copShift.wk small hb hi bits clock₀ off
  have right := right_input_of_unmarked d' Q' o' a' g' W' s' p₀' z' h' b' i
    hQ ho hd odd hW size large hb hi clock₀ off bits
  exact .andI (.impI bounds.andE₁.wk) (.andI right (.impI bounds.andE₂.wk))

theorem target_of_unmarked (d Q o a g W s p₀ z h p j A D : PTm n) (B : ZT n)
    (hQ : Γ ⊢[PRAAx] le one Q) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] le two (Q*W))
    (hg : Γ ⊢[PRAAx] le one g) (scheduled : Γ ⊢[PRAAx] le (TwistChoiceCount.width Q g h) W)
    (hd : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (class7 : Γ ⊢[PRAAx] rem (succ d) (num 8) ≐ num 7)
    (cop : Γ ⊢[PRAAx] gcd (conductor Q o) (succ d) ≐ one)
    (small : Γ ⊢[PRAAx] le (conductor Q o*succ d) (pw (Q*W) (two*g)))
    (bits : Γ ⊢[PRAAx] le (detectorBits (pw (Q*W) g)) s)
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision Q g W) p₀)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters Q a (selectorData Q g W s p₀ z)) ≐ zero)
    (hD : Γ ⊢[PRAAx] le one D) (hp : Γ ⊢[PRAAx] le (commonHarmonicClock (Q*W) g) p)
    (hj : Γ ⊢[PRAAx] le (stripHeight (Q*W) g h) j)
    (hA : Γ ⊢[PRAAx] le (two*A) (num 3*D)) (hRight : Γ ⊢[PRAAx] le (num 9*D) (g*A))
    (hB : Γ ⊢[PRAAx] le (zabs B) (h*D)) :
    let S := Q*W
    let Y := stripHeight S g h
    let t := pw S g
    let C := S*S+num 3
    let P := storedResidual d Q o s t z Y C
    Γ ⊢[PRAAx] bounded (evaluate P (node A B D))
      (num 4*succ (boundaryRadius (num 33) (num 26))) (pw two (num 20)*(S*S)) := by
  intro S Y t C P
  let m := storedDegree t z Y C
  let N := degree m m m
  let b := computedMeshFloor P N S g h p j*D
  have mesh : Γ ⊢[PRAAx] le one (computedMeshFloor P N S g h p j) := Common.one_le_succ _
  have hb : Γ ⊢[PRAAx] le one b := Common.one_le_mul _ _ mesh hD
  exact (target_of_boundary d Q o s g W z h p j A D B hQ hg scheduled hD hp hj hA hRight hB)
    (boundary_of_unmarked d Q o a g W s p₀ z h b hQ ho hW size hg scheduled
      hd odd class7 cop small hb bits clock₀ off)

#print axioms boundary_of_unmarked
#print axioms target_of_unmarked

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedReportTarget
