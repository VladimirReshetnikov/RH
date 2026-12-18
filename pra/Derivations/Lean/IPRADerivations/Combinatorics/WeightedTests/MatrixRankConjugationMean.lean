import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalMeanCorrelation
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankConjugation

/-! # Averaging over all conjugations of simultaneous ranks

The conjugation by gh applies the conjugations by g and h in order.
Left multiplication by g therefore reindexes the average at the new
rank, so its square sum is the average of the correlations. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalPermutationSum (range_at)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalPermutationSum (reindexes subst_reindexes subst_permutes)
open RationalSignedPairing (mean meanData subst_meanData invariant correlations squares
  total_at orbit_at moved_at mean_of_correlations)
open RationalSumLinearity (scaled_term)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f i g h : PTm n}

theorem conjugation_compose (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hh : Γ ⊢[PRAAx] lt h (total q p d f))
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) :
    let u := args q p d f
    let gh := inst2 (permutation false) h (pairT g u)
    Γ ⊢[PRAAx] inst2 conjugation i (pairT gh u) ≐
      inst2 conjugation (inst2 conjugation i (pairT g u)) (pairT h u) := by
  intro u gh
  have ig := range_at _ _ _ _ (permutes_ranks hq hp hi).andE₂.andE₁ hg
  have prod := range_at _ _ _ _ (permutes_ranks hq hp hg).andE₁ hh
  have ci := range_at _ _ _ _ (permutes_conjugation hq hp hg).andE₁ hi
  refine (conjugation_relative i gh u).eqTrans ?_
  refine (congrInst2 _ (.eqRefl _) (Common.congrPairT (permutation_mixed hq hp hi hg hh)
    (.eqRefl _))).eqTrans ((permutation_compose hq hp ig hh prod).eqTrans ?_)
  refine Prf.eqTrans ?_ (conjugation_at hq hp hh ci).eqSymm
  exact congrInst2 _ ((permutation_mixed hq hp ig hg hh).eqTrans
    (congrInst2 _ (.eqRefl _) (Common.congrPairT (conjugation_relative i g u).eqSymm
      (.eqRefl _)))) (.eqRefl _)

theorem mean_conjugate (Y : PTm 2) (y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hi : Γ ⊢[PRAAx] lt i (total q p d f)) :
    let u := args q p d f
    let z := meanData (total q p d f) u y
    Γ ⊢[PRAAx] inst2 (mean conjugation Y) (inst2 conjugation i (pairT g u)) z ≐
      inst2 (mean conjugation Y) i z := by
  apply Prf.eqSymm
  refine (scaled_term _ _ _ _).eqTrans (Prf.eqTrans ?_ (scaled_term _ _ _ _).eqSymm)
  refine RationalAlgebra.multiply_congr (.eqRefl _) ?_
  refine (total_at _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (total_at _ _ _ _ _ _).eqSymm)
  apply RationalPermutationSum.sum_eq (permutes_ranks hq hp hg)
  unfold reindexes
  ipra_enter [hh] with [hq,hp,hg,hi] using [subst_total,subst_args,subst_inst2,subst_pairT]
  refine (orbit_at _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (orbit_at _ _ _ _ _ _).eqSymm)
  refine (moved_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (moved_at _ _ _ _ _).eqSymm)
  exact congrInst2 Y (conjugation_compose hq hp hg hh hi) (.eqRefl _)

theorem mean_invariant (Y : PTm 2) (d f y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let N := total q p d f
    let u := args q p d f
    Γ ⊢[PRAAx] invariant conjugation undoConjugation (mean conjugation Y) N N (meanData N u y) u := by
  unfold invariant
  ipra_enter [hg] with [hq,hp] using [subst_total,subst_args,subst_meanData,
    subst_permutes,subst_reindexes]
  refine .andI (permutes_conjugation hq hp hg) ?_
  unfold reindexes
  ipra_enter [hi] with [hq,hp,hg] using [subst_total,subst_args,subst_meanData,subst_inst2]
  exact mean_conjugate Y _ hq hp hg hi

theorem mean_bound {Y : PTm 2} {y B : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (cap : Γ ⊢[PRAAx] rationalLE (correlations conjugation Y (total q p d f)
      (total q p d f) (args q p d f) y) (natCode (total q p d f*B))) :
    let N := total q p d f
    let u := args q p d f
    Γ ⊢[PRAAx] rationalLE (squares (mean conjugation Y) N (meanData N u y)) (natCode B) :=
  mean_of_correlations (total_pos d f hq hp) (mean_invariant Y d f y hq hp) cap

#print axioms conjugation_compose
#print axioms mean_invariant
#print axioms mean_bound

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
