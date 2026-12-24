import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPermutationImage
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicLabelSelection
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicMatchedStep
import IPRADerivations.Foundations.GeneratedModels.StoppingStage

/-! # A sieve step from multiplication on the list and on the labels

Multiplication by the prime at t gives an image of each position up
to the size cutoff. The image stops at t + 1 precisely when the source
has survived through t. Only these removed rows need preimages. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.StoppingStage (stops_iff loss_iff)
open RationalPartialReindex (matching)
open RationalPermutationSum (permutes image_iff)

structure labelProduct (M : PRAModel) (x : M.V) (N r X t q z : PTm 1)
    (u stop f b p : PTm 2) (A : PTm 3) : Prop where
  maps : matching M x f b N N (var 0)
  size : ∀ l, lt l N ∈ theory M x → lt (inst2 f l (var 0)) N ∈ theory M x →
    (inst2 u (inst2 f l (var 0)) (var 0) ≐ q * inst2 u l (var 0)) ∈ theory M x
  cut : ∀ l, lt l N ∈ theory M x → lt (inst2 f l (var 0)) N ∉ theory M x →
    le X (q * inst2 u l (var 0)) ∈ theory M x
  divides : ∀ l, lt l N ∈ theory M x → (inst2 stop l (var 0) ≐ succ t) ∈ theory M x →
    lt (inst2 b l (var 0)) N ∈ theory M x
  first : ∀ l, lt l N ∈ theory M x → lt (inst2 f l (var 0)) N ∈ theory M x →
    ((inst2 stop (inst2 f l (var 0)) (var 0) ≐ succ t) ∈ theory M x ↔
      lt t (inst2 stop l (var 0)) ∈ theory M x)
  action : ∀ l j, lt l N ∈ theory M x → lt j r ∈ theory M x →
    lt (inst2 f l (var 0)) N ∈ theory M x →
    (inst3 A (inst2 f l (var 0)) j (var 0) ≐ inst2 p (inst3 A l j (var 0)) z) ∈ theory M x

theorem labelProduct.matching_step {M : PRAModel} {x : M.V} {N r X t q z : PTm 1}
    {u stop f b p back : PTm 2} {A : PTm 3}
    (h : labelProduct M x N r X t q z u stop f b p A)
    (perm : permutes p back r z ∈ theory M x)
    (range : ∀ l j, lt l N ∈ theory M x → lt j r ∈ theory M x →
      lt (inst3 A l j (var 0)) r ∈ theory M x) :
    matched M x r N X q z u back f b (liveLabel M x stop A t) (liveLabel M x stop A (succ t)) := by
  refine ⟨h.maps,h.size,h.cut,?_⟩
  intro i j l hi hj hl
  refine ⟨?_,?_,?_⟩
  · rintro ⟨live,label⟩
    exact ⟨ipra_fact [live] => le_of_lt live,label⟩
  · rintro missing ⟨live,label⟩
    refine ⟨?_,label⟩
    by_contra off
    have preimage := h.divides l hl (stops_iff.mp ⟨live,off⟩)
    apply off
    ipra_derive [missing,preimage]
    exact le_lt_absurd _ missing preimage
  · intro hit
    unfold liveLabel
    rw [loss_iff,h.first l hl hit]
    exact and_congr_right fun _ => image_iff perm hi (range l j hl hj) (h.action l j hl hj hit)

#print axioms labelProduct.matching_step

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper
