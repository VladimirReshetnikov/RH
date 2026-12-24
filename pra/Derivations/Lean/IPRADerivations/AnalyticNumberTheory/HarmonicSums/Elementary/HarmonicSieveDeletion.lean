import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalListDeletion
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPartialPullback
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicSieveCell

/-! # A sieve step by deleting rows along a partial bijection

The permutation acts on the matrix labels. The partial bijection acts
on positions in the lists, using the same two maps for every cell.
For a prime of size q the intended maps multiply and divide by that
prime, returning an out-of-range index for a missing image. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open BinaryDamping (damped row)
open RationalArgmin (rationalEq)
open RationalArithmetic (add multiply)
open RationalFiniteSum (deletion)
open RationalGaussianEmbedding (scalarZero)
open RationalPartialReindex (matching pull)
open RationalPermutationSum (permutes)

theorem sieveStep.of_deletion {M : PRAModel} {x : M.V} {N m V q S T r z : PTm 1}
    {p back H W forward inverse : PTm 2} {F G : PTm 1 → PTm 1 → PTm 2}
    (perm : permutes p back r z ∈ theory M x)
    (before : cellLists M x S r N W F) (after : cellLists M x T r N W G)
    (maps : matching M x forward inverse N N (var 0))
    (parts : ∀ i j, lt i r ∈ theory M x → lt j r ∈ theory M x →
      let y := (var 0 : PTm 1)
      let t := damped m (pw two V) q
      ∃ R, (∀ l, lt l N ∈ theory M x →
          rationalEq (inst2 (F i j) l y) (add (inst2 (G i j) l y) (inst2 R l y)) ∈ theory M x) ∧
        (∀ l, lt l N ∈ theory M x → le N (inst2 inverse l y) ∈ theory M x →
          rationalEq (inst2 R l y) scalarZero ∈ theory M x) ∧
        ∀ l, lt l N ∈ theory M x →
          row M x m V q (inst2 (pull forward R N) l y)
            (multiply t (inst2 (F (inst2 back i z) j) l y)) (inst2 H l y) (inst2 W l y)) :
    sieveStep M x N m V q H W S T r p z := by
  apply sieveStep.of_cells perm before
  intro i j hi hj
  obtain ⟨R,split,support,rows⟩ := parts i j hi hj
  exact ⟨pull forward R N, deletion (before i j hi hj).1 (after i j hi hj).1
    split (maps.sum_pull support), rows⟩

#print axioms sieveStep.of_deletion

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper
