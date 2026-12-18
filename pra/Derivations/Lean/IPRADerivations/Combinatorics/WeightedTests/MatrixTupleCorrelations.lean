import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalMeanCorrelation
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleSlices
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankConjugation
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankUnit

/-! # Conjugation correlations on a single factor

Conjugation fixes the identity in the unused factor. The inner sum
therefore stays on the identity slice, and the outer sum counts each
conjugator of the active factor with constant multiplicity. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode)
open GaussianRationalPermutationSum (range_at)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq multiply_rationalEq_congr multiply_zero_left)
open RationalGaussianEmbedding (subst_scalarZero)
open RationalPermutationSum (permutes subst_permutes)
open RationalSignedPairing (dot_at moved moved_at correlation correlation_at correlations)

variable {n : ℕ} {Γ : List (Fm PTm n)} {side : Bool} {q p d f x y w v i g : PTm n}
    {F H R S V : PTm 2}

theorem conjugation_zero (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    Γ ⊢[PRAAx] inst2 conjugation zero (pairT g (args q p d f)) ≐ zero :=
  (conjugation_at hq hp hg (total_pos d f hq hp)).eqTrans
    ((congrInst2 _ (zero_product hq hp hg) (.eqRefl _)).eqTrans (relative_self hq hp hg))

theorem factor_conjugation_zero (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hi : Γ ⊢[PRAAx] lt i (total q p d f))
    (hit : Γ ⊢[PRAAx] factorRank side q p d f i ≐ zero) :
    Γ ⊢[PRAAx] factorRank side q p d f (inst2 conjugation i (pairT g (args q p d f))) ≐ zero := by
  have e := factor_congr side hq hp hg hg hi hit
  ipra_rw [← conjugation_relative i g (args q p d f),← conjugation_relative zero g (args q p d f),
    conjugation_zero hq hp hg] at e using [subst_factorRank]
  exact e.eqTrans (factor_zero side d f hq hp)

def conjugatesAt (side : Bool) (R V : PTm 2) (q p d f w v g : PTm n) :=
  let project := coordinate side R (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (Syn.shift w)
  Fm.all (lt (var 0) (total (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)) ⟶
    project (inst2 conjugation (var 0) (pairT (Syn.shift g)
      (args (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)))) ≐
    inst2 V (project (var 0)) (pairT (project (Syn.shift g)) (Syn.shift v)))

def conjugates (side : Bool) (R V : PTm 2) (q p d f w v : PTm n) :=
  Fm.all (lt (var 0) (total (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)) ⟶
    conjugatesAt side R V (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift w) (Syn.shift v) (var 0))

ipra_subst conjugatesAt [subst_coordinate,subst_inst2,subst_args,Syn.shift_subst,Syn.subst_shift]
ipra_subst conjugates [subst_conjugatesAt,Syn.shift_subst,Syn.subst_shift]

theorem conjugates_at (h : Γ ⊢[PRAAx] conjugatesAt side R V q p d f w v g)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) :
    let project := coordinate side R q p d f w
    Γ ⊢[PRAAx] project (inst2 conjugation i (pairT g (args q p d f))) ≐
      inst2 V (project i) (pairT (project g) v) := by
  ipra_elim h at i with [hi] using [conjugatesAt,subst_coordinate,subst_inst2,subst_args,subst_total]

theorem dot_slice (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (perm : Γ ⊢[PRAAx] permutes R S (factorSize side q p d f) w)
    (read : Γ ⊢[PRAAx] slice side F H R q p d f x y w)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f))
    (act : Γ ⊢[PRAAx] conjugatesAt side R V q p d f w v g) :
    let a := coordinate side R q p d f w g
    Γ ⊢[PRAAx] RationalSignedPairing.dot F (moved conjugation F) (total q p d f) x (pairT (pairT g (args q p d f)) x) ≐
      RationalSignedPairing.dot H (moved V H) (factorSize side q p d f) y (pairT (pairT a v) y) := by
  refine sum_slice hq hp perm ?_
  unfold slice
  ipra_enter [hi] with [hq,hp,read,hg,act] using
    [subst_slice,subst_conjugatesAt,subst_sliceAt,subst_coordinate,subst_args]
  have first := slice_at read hi
  have second := slice_at read (range_at _ _ _ _ (permutes_conjugation hq hp hg).andE₁ hi)
  have e := conjugates_at act hi
  dsimp only [sliceAt]
  ipra_rw [dot_at H,dot_at F,moved_at V,moved_at conjugation,← e] using [subst_inst2,subst_multiply,subst_rationalEq]
  refine .andI (.impI ?_) (.impI ?_)
  · exact rationalEq_of_eq (multiply_rationalEq_congr (first.andE₁.wk.impE .hyp0)
      (second.andE₁.wk.impE (factor_conjugation_zero hq.wk hp.wk hg.wk hi.wk .hyp0)))
  · exact (multiply_congr (first.andE₂.wk.impE .hyp0) (.eqRefl _)).eqTrans (multiply_zero_left _)

theorem correlations_slice (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (perm : Γ ⊢[PRAAx] permutes R S (factorSize side q p d f) w)
    (read : Γ ⊢[PRAAx] slice side F H R q p d f x y w)
    (act : Γ ⊢[PRAAx] conjugates side R V q p d f w v) :
    let N := total q p d f
    let A := factorSize side q p d f
    let B := factorSize (!side) q p d f
    Γ ⊢[PRAAx] correlations conjugation F N N (args q p d f) x ≐
      multiply (natCode B) (correlations V H A A v y) := by
  refine sum_copies hq hp perm ?_
  unfold copies
  ipra_enter [hg] with [hq,hp,perm,read] using
    [subst_permutes,subst_slice,subst_factorSize,subst_coordinate,subst_inst2,subst_rationalEq,
      subst_args,RationalSignedPairing.subst_args]
  have e := dot_slice hq hp perm read hg (act.allOpen.wk.impE hg)
  exact rationalEq_of_eq ((correlation_at _ _ _ _ _ _).eqTrans
    (e.eqSymm.eqTrans (correlation_at _ _ _ _ _ _).eqSymm))

#print axioms factor_conjugation_zero
#print axioms correlations_slice

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
