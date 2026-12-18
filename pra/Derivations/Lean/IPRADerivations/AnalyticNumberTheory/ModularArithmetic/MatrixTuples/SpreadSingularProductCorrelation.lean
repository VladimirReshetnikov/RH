import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularProductSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitPermutations

/-! # Product law for conjugation correlations

Separate the summation over inputs and then the summation over
conjugators. The survivor program uses the opposite conjugation
convention, which does not change a full dot product. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (conjugation permutes_conjugation factorModulus subst_factorModulus)
open GaussianRationalPermutationSum (range_at)
open RationalAlgebra (multiply_congr)
open RationalNaturalProducts (multiply_shuffle)
open RationalSignedPairing (moved moved_at dotBody dot_at correlation correlation_at correlations
  subst_args permutations correlations_inverse)
open SpreadSplit (parameters subst_parameters conjugate reverseConjugate conjugation_perm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f x y z c g i : PTm n} {F G H : PTm 2}

private def shiftedArg (q d f g y : PTm n) := pairT (pairT g (pairT (parameters q d f) y)) y

ipra_subst shiftedArg [subst_parameters]

private theorem shifted_factor (side : Bool) (G : PTm 2) (y : PTm n)
    (hq : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] field p d)
    (hg : Γ ⊢[PRAAx] lt g (Simultaneous.total q p d f))
    (hi : Γ ⊢[PRAAx] lt i (Simultaneous.total q p d f)) :
    let r := groupFactor side q p d f
    let j := inst2 conjugation i (pairT g (Simultaneous.args q p d f))
    Γ ⊢[PRAAx] inst2 G (r j) y ≐ inst2 (moved reverseConjugate G) (r i)
      (shiftedArg (factorModulus side q p) d f (r g) y) :=
  (congrInst2 G (groupFactor_conjugation side y hq hp hg hi) (.eqRefl _)).eqTrans
    (moved_at _ _ _ _ _).eqSymm

private theorem dot_factor (hq : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] field p d)
    (h : Γ ⊢[PRAAx] groupProduct F G H q p d f c x y z)
    (hg : Γ ⊢[PRAAx] lt g (Simultaneous.total q p d f))
    (hi : Γ ⊢[PRAAx] lt i (Simultaneous.total q p d f)) :
    let a := groupFactor false q p d f
    let b := groupFactor true q p d f
    let l := shiftedArg q d f (a g) y
    let r := shiftedArg p d f (b g) z
    let t := pairT (pairT g (Simultaneous.args q p d f)) x
    Γ ⊢[PRAAx] inst2 (dotBody F (moved conjugation F)) i (pairT x t) ≐
      RationalArithmetic.multiply (RationalArithmetic.multiply c c) (RationalArithmetic.multiply
        (inst2 (dotBody G (moved reverseConjugate G)) (a i) (pairT y l))
        (inst2 (dotBody H (moved reverseConjugate H)) (b i) (pairT z r))) := by
  intro a b l r t
  have hj := range_at _ _ _ _ (permutes_conjugation hq.andE₁ hp.andE₁ hg).andE₁ hi
  refine (dot_at _ _ _ _ _).eqTrans ((multiply_congr (groupProduct_at h hi)
    ((moved_at _ _ _ _ _).eqTrans (groupProduct_at h hj))).eqTrans ?_)
  refine (multiply_shuffle _ _ _ _).eqTrans (multiply_congr (.eqRefl _) ?_)
  refine (multiply_shuffle _ _ _ _).eqTrans (multiply_congr ?_ ?_)
  · exact (multiply_congr (.eqRefl _) (shifted_factor false G y hq hp hg hi)).eqTrans
      (dot_at _ _ _ _ _).eqSymm
  exact (multiply_congr (.eqRefl _) (shifted_factor true H z hq hp hg hi)).eqTrans
    (dot_at _ _ _ _ _).eqSymm

def correlationArgs (q d f y : PTm n) :=
  RationalSignedPairing.args (survivors q d f) (pairT (parameters q d f) y) y

ipra_subst correlationArgs [RationalSignedPairing.subst_args,subst_survivors,subst_parameters]

theorem groupProduct_correlation (hq : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] field p d)
    (h : Γ ⊢[PRAAx] groupProduct F G H q p d f c x y z) :
    Γ ⊢[PRAAx] groupProduct (correlation conjugation F) (correlation reverseConjugate G)
      (correlation reverseConjugate H) q p d f (RationalArithmetic.multiply c c)
      (RationalSignedPairing.args (Simultaneous.total q p d f) (Simultaneous.args q p d f) x)
      (correlationArgs q d f y) (correlationArgs p d f z) := by
  unfold groupProduct
  ipra_enter [hg] with [hq,hp,h] using [Simultaneous.subst_total,Simultaneous.subst_args,
    subst_groupProduct,subst_groupFactor,subst_correlationArgs,RationalSignedPairing.subst_args,subst_inst2,subst_field,
    RationalArithmetic.subst_multiply]
  refine (correlation_at _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (multiply_congr (.eqRefl _)
    (multiply_congr (correlation_at _ _ _ _ _ _).eqSymm (correlation_at _ _ _ _ _ _).eqSymm)))
  apply sum_groupProduct hq hp
  unfold groupProduct
  ipra_enter [hi] with [hq,hp,h,hg] using [Simultaneous.subst_total,Simultaneous.subst_args,
    subst_groupProduct,subst_groupFactor,subst_inst2,subst_field,subst_parameters,subst_survivors,
    RationalArithmetic.subst_multiply]
  exact dot_factor hq hp h hg hi

def fullCorrelation (G : PTm 2) (q d f y : PTm n) :=
  let N := survivors q d f
  correlations conjugate G N N (pairT (parameters q d f) y) y

ipra_subst fullCorrelation [RationalSignedPairing.subst_correlations,subst_survivors,subst_parameters]

theorem fullCorrelation_reverse (G : PTm 2) (f y : PTm n) (hq : Γ ⊢[PRAAx] field q d) :
    let N := survivors q d f
    Γ ⊢[PRAAx] correlations reverseConjugate G N N (pairT (parameters q d f) y) y ≐
      fullCorrelation G q d f y := by
  apply correlations_inverse
  unfold permutations
  ipra_enter [hg] with [hq] using [subst_field,subst_survivors,subst_parameters,RationalPermutationSum.subst_permutes]
  exact conjugation_perm _ _ _ _ _ hq hg

theorem correlations_groupProduct (hq : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] field p d)
    (h : Γ ⊢[PRAAx] groupProduct F G H q p d f c x y z) :
    let N := Simultaneous.total q p d f
    Γ ⊢[PRAAx] correlations conjugation F N N (Simultaneous.args q p d f) x ≐
      RationalArithmetic.multiply (RationalArithmetic.multiply c c) (RationalArithmetic.multiply
        (fullCorrelation G q d f y) (fullCorrelation H p d f z)) :=
  (sum_groupProduct hq hp (groupProduct_correlation hq hp h)).eqTrans
    (multiply_congr (.eqRefl _) (multiply_congr (fullCorrelation_reverse G f y hq)
      (fullCorrelation_reverse H f z hp)))

#print axioms groupProduct_correlation
#print axioms correlations_groupProduct

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
