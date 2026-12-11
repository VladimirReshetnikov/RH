import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryBoundaryFromPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryStoredSubstitution
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripTargetAddress

/-! The quantified boundary and rational-target residual for the exact
ordinary stored polynomial, from the remaining left prefix estimate. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryBoundaryClosure

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open RectangularGridIndex (column last)
open TwistChoiceSelection (parameters)
open TwistThetaOrdinaryBoundaryFromPrefix (edge_inputs_of_left_prefix)
open TwistThetaOrdinaryStoredMellinBounds (storedPlainPrefix)
open TwistThetaOrdinaryStoredResidual (storedResidual stored_residual_length)
open TwistThetaOrdinaryStoredSubstitution (subst_storedPlainPrefix subst_storedResidual)
open TwistThetaOrdinaryStripResidual (degree)
open TwistThetaOrdinaryUniformRight (storedDegree)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaStripBoundaryInputs (edgeInputsAt gridPoint boundaryRadius)
open TwistThetaStripCertifiedBoundary (originalBoundaryInputs)
open TwistThetaStripGrid (width height)
open TwistThetaStripExponentCoordinates (node)
open TwistThetaStripInteriorCaps (computedMeshFloor)
open TwistThetaStripInteriorRecovery (commonHarmonicClock)
open TwistThetaStripNormalizationSchedule (stripHeight base_large)
open TwistThetaStripTargetAddress (recover_at_rational_target)
open TwistThetaWidthRefinedScores (widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The stored plain prefix is bounded at every indexed left vertex. -/
def leftPrefixInputs (F Y b C : PTm n) : Fm PTm n :=
  .all (le (var 0) (last (width (Syn.shift b)) (height (Syn.shift Y) (Syn.shift b))) ⟶
    ((column (width (Syn.shift b)) (var 0) ≐ zero) ⟶
      bounded (evaluate (Syn.shift F) (gridPoint (Syn.shift Y) (Syn.shift b) (var 0))) (Syn.shift C) one))

ipra_subst leftPrefixInputs [TwistThetaStripBoundaryInputs.gridPoint, Syn.subst_shift, Syn.shift_subst]
ipra_subst selectorData [TwistThetaPrimitiveCatalogueEntries.catalogueDataAtTime, GeneratedExponentTables.subst_count]
ipra_subst TwistChoiceCount.width [TwistChoiceCount.widthExponent, TwistChoiceCount.slack,
  TwistChoiceCount.meanConst, TwistChoiceCount.gammaExponent]

set_option maxHeartbeats 1000000 in
/-- The left-prefix input supplies the complete finite strip certificate
on the very same computed ordinary residual polynomial. -/
theorem boundary_of_left_prefix (d q a g W s p₀ z h b : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] le two (q*W))
    (hg : Γ ⊢[PRAAx] le one g) (large : Γ ⊢[PRAAx] le (num 48) (pw (q*W) g))
    (scheduled : Γ ⊢[PRAAx] le (TwistChoiceCount.width q g h) W)
    (hb : Γ ⊢[PRAAx] le one b) (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q g W) p₀)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters q a (selectorData q g W s p₀ z)) ≐ zero) :
    let Y := stripHeight (q*W) g h
    let t := pw (q*W) g
    let C := (q*W)*(q*W)+num 3
    (Γ ⊢[PRAAx] leftPrefixInputs (storedPlainPrefix d t z Y C) Y b (two*C)) →
    (Γ ⊢[PRAAx] originalBoundaryInputs (storedResidual d t z Y C) (q*W) g h b (num 33) (num 26)) := by
  intro Y t C left
  unfold originalBoundaryInputs
  ipra_enter [hi] with [hd, odd, hq, hW, size, hg, large, scheduled, hb, clock₀, off, left]
    using [Y, t, C, AnalyticNumberTheory.Fermat.subst_prime, TwistThetaWidthRefinedScores.subst_widthPrecision,
      subst_leftPrefixInputs, subst_selectorData, subst_inst2, subst_storedPlainPrefix, subst_storedResidual]
  ipra_scope i sh Δ
  ipra_specialize left at i as prefixBound with [hi] using [leftPrefixInputs, TwistThetaStripBoundaryInputs.gridPoint]
  exact (edge_inputs_of_left_prefix (sh d) (sh q) (sh a) (sh g) (sh W) (sh s) (sh p₀) (sh z) (sh h) (sh b) i
    hd odd hq hW size hg large scheduled hb hi clock₀ off) prefixBound

set_option maxHeartbeats 900000 in
/-- The ordinary residual at the literal rational target is bounded
once the left prefixes at the computed refining mesh are paid. -/
theorem target_of_left_prefix (d q a g W s p₀ z h p j A D : PTm n) (B : ZT n)
    (hd : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] le two (q*W))
    (hg : Γ ⊢[PRAAx] le one g) (large : Γ ⊢[PRAAx] le (num 48) (pw (q*W) g))
    (scheduled : Γ ⊢[PRAAx] le (TwistChoiceCount.width q g h) W)
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q g W) p₀)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters q a (selectorData q g W s p₀ z)) ≐ zero)
    (hD : Γ ⊢[PRAAx] le one D) (hp : Γ ⊢[PRAAx] le (commonHarmonicClock (q*W) g) p)
    (hj : Γ ⊢[PRAAx] le (stripHeight (q*W) g h) j)
    (hA : Γ ⊢[PRAAx] le (two*A) (num 3*D)) (hRight : Γ ⊢[PRAAx] le (num 9*D) (g*A))
    (hB : Γ ⊢[PRAAx] le (zabs B) (h*D)) :
    let S := q*W
    let Y := stripHeight S g h
    let t := pw S g
    let C := S*S+num 3
    let P := storedResidual d t z Y C
    let m := storedDegree t z Y C
    let N := degree m m m
    let b := computedMeshFloor P N S g h p j*D
    (Γ ⊢[PRAAx] leftPrefixInputs (storedPlainPrefix d t z Y C) Y b (two*C)) →
    (Γ ⊢[PRAAx] bounded (evaluate P (node A B D))
      (num 4*succ (boundaryRadius (num 33) (num 26))) (pw two (num 20)*(S*S))) := by
  intro S Y t C P m N b left
  have mesh : Γ ⊢[PRAAx] le one (computedMeshFloor P N S g h p j) := Common.one_le_succ _
  have hb : Γ ⊢[PRAAx] le one b := Common.one_le_mul _ _ mesh hD
  have boundary := (boundary_of_left_prefix d q a g W s p₀ z h b hd odd hq hW size hg large scheduled hb clock₀ off) left
  exact recover_at_rational_target P N S g h p j A D (num 33) (num 26) B hg
    (base_large q g h W hq hg scheduled) hD hp hj (stored_residual_length d t z Y C) hA hRight hB boundary

#print axioms boundary_of_left_prefix
#print axioms target_of_left_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryBoundaryClosure
