import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.ReciprocalMaskBound
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalDeletionBound
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPullbackMask
import IPRADerivations.Foundations.GeneratedModels.StoppingStage

/-! # A scalar sieve step with ordinary reciprocals

The lost weight at an image is the source weight divided by q.
A missing image contributes zero. Thus the total loss is at most
one q-th of the previous sum, regardless of the overflow cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicSieve

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.StoppingStage (stops_iff)
open BinaryDamping (mask_mul_le)
open GaussianEuclideanDistanceName (fraction)
open RationalArgmin (rationalEq rationalEq_congr rationalLE)
open RationalArithmetic (multiply)
open RationalDivision (subtract)
open RationalFiniteSum (sum deletion_bound)
open RationalGaussianEmbedding (scalarOne)
open RationalMask (pick removed removed_at)
open RationalNonnegativePowers (fraction_congr)
open RationalPartialReindex (matching pull pull_pick)

def reciprocalList (M : PRAModel) (x : M.V) (u stop F : PTm 2) (N t s : PTm 1) : Prop :=
  rationalEq s (sum F N (var 0)) ∈ theory M x ∧
  ∀ l, lt l N ∈ theory M x →
    pick M x (lt t (inst2 stop l (var 0)) ∈ theory M x)
      (inst2 F l (var 0)) (fraction one (inst2 u l (var 0)))

theorem reciprocalList.step {M : PRAModel} {x : M.V} {u stop F G f b : PTm 2} {N t s v q : PTm 1}
    (before : reciprocalList M x u stop F N t s)
    (after : reciprocalList M x u stop G N (succ t) v)
    (hq : le one q ∈ theory M x)
    (size : ∀ l, lt l N ∈ theory M x → le one (inst2 u l (var 0)) ∈ theory M x)
    (maps : matching M x f b N N (var 0))
    (product : ∀ l, lt l N ∈ theory M x → lt (inst2 f l (var 0)) N ∈ theory M x →
      (inst2 u (inst2 f l (var 0)) (var 0) ≐ q * inst2 u l (var 0)) ∈ theory M x)
    (divides : ∀ l, lt l N ∈ theory M x → (inst2 stop l (var 0) ≐ succ t) ∈ theory M x →
      lt (inst2 b l (var 0)) N ∈ theory M x)
    (first : ∀ l, lt l N ∈ theory M x → lt (inst2 f l (var 0)) N ∈ theory M x →
      ((inst2 stop (inst2 f l (var 0)) (var 0) ≐ succ t) ∈ theory M x ↔
        lt t (inst2 stop l (var 0)) ∈ theory M x)) :
    rationalLE (multiply (subtract scalarOne (fraction one q)) s) v ∈ theory M x := by
  have diff (l) (hl : lt l N ∈ theory M x) :
      pick M x ((inst2 stop l (var 0) ≐ succ t) ∈ theory M x)
        (inst2 (removed F G) l (var 0)) (fraction one (inst2 u l (var 0))) := by
    rw [removed_at,← stops_iff]
    exact (before.2 l hl).diff (after.2 l hl) (fun a => ipra_fact [a] => le_of_lt a)
  refine deletion_bound (R := removed F G) (A := pull f (removed F G) N) before.1 after.1
    ?_ (maps.sum_pull ?_) ?_
  · intro l _
    rw [removed_at]
    ipra_derive []
    exact RationalMask.split _ _
  · intro l hl miss
    apply (diff l hl).2
    intro lost
    exact (show Fm.bot ∈ theory M x from
      ipra_fact [miss,hit := divides l hl lost] => le_lt_absurd _ miss hit)
  · intro l hl
    refine mask_mul_le hq (size l hl) (before.2 l hl) (pull_pick fun hit => ?_)
    have image := diff _ hit
    rw [first l hl hit] at image
    refine ⟨fun live => ?_,image.2⟩
    ipra_derive [a := image.1 live,e := product l hl hit]
    exact rationalEq_congr (.eqRefl _) (fraction_congr (.eqRefl _) e) a

#print axioms reciprocalList.step

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicSieve
