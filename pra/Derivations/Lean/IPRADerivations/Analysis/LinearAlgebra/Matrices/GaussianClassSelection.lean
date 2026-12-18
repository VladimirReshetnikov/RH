import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianInvariantCut
import IPRADerivations.Combinatorics.WeightedTests.MatrixSampleCosets

/-! # An initial set of cosets is fixed by each sampled translation -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB inst2_sgB)
open LeanProofs.IPRA.Foundations.BoundedClasses (laws subst_laws prefixTest prefix_eq data subst_data)
open Simultaneous (args permutation subst_factorRank permutes_ranks rightDifference_recover)
open GaussianRationalPermutationSum (range_at)
open RationalCoordinateProjection (fixed subst_fixed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f x y i g : PTm n} {K : PTm 2}

theorem coset_fixed (R : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] laws (Simultaneous.Samples.relation K) (Simultaneous.total q p d f)
      (Simultaneous.Samples.data q p d f x y))
    (hg : Γ ⊢[PRAAx] lt g (Simultaneous.total q p d f))
    (a : Γ ⊢[PRAAx] Simultaneous.Samples.both K q p d f x y g) :
    let w := prefixTest (Simultaneous.Samples.relation K)
    let N := Simultaneous.total q p d f
    let t := data N R (Simultaneous.Samples.data q p d f x y)
    Γ ⊢[PRAAx] fixed (sgB w) (permutation true) N t (pairT g (args q p d f)) := by
  dsimp only [fixed]
  ipra_enter [hi] with [hq,hp,h,hg,a] using [Simultaneous.subst_total,Simultaneous.subst_args,
    Simultaneous.Samples.subst_both,Simultaneous.Samples.subst_data,subst_laws,subst_data,subst_inst2]
  have hj := range_at _ _ _ _ (permutes_ranks hq hp hg).andE₂.andE₁ hi
  rw [inst2_sgB,inst2_sgB]
  refine Common.congrSg (prefix_eq _ h hj hi (Simultaneous.Samples.relate ?_))
  ipra_rw [rightDifference_recover hq hp hg hi] using [Simultaneous.Samples.subst_both]
  exact a

theorem coset_weights (R : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] laws (Simultaneous.Samples.relation K) (Simultaneous.total q p d f)
      (Simultaneous.Samples.data q p d f x y)) :
    let w := prefixTest (Simultaneous.Samples.relation K)
    let t := data (Simultaneous.total q p d f) R (Simultaneous.Samples.data q p d f x y)
    Γ ⊢[PRAAx] retainedWeights K (sgB w) q p d f t x y := by
  dsimp only [retainedWeights]
  ipra_enter [hg,a,b] with [hq,hp,h] using [Simultaneous.subst_total,Simultaneous.subst_args,
    Simultaneous.Samples.subst_data,subst_laws,subst_data,subst_inst2,subst_factorRank,subst_fixed]
  exact coset_fixed _ hq hp h hg (.andI a b)

#print axioms coset_fixed
#print axioms coset_weights

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
