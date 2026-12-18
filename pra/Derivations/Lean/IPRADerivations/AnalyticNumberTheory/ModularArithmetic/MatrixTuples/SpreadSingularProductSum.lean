import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumSegments
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalCorrelationScale
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularCodeFactor
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleSums

/-! # Separated sums in survivor coordinates

The two single-modulus ranks are pulled back along their respective
enumeration permutations. A common scalar can be absorbed into the
first sum before applying the Cartesian factorization. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (separated sum_separated factorRank subst_factorRank)
open RationalAlgebra (multiply_associative multiply_congr)
open RationalArgmin (subst_rationalEq)
open RationalArithmetic (subst_multiply)
open RationalDivision (rationalEq_of_eq)
open RationalFiniteSum (sum)
open RationalPermutationSum (reindexes sum_eq)
open RationalSignedPairing (moved moved_at)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)
open RationalSumSegments (sum_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f x y z c i : PTm n} {F G H : PTm 2}

theorem sum_toGroup (G : PTm 2) (f y : PTm n) (h : Γ ⊢[PRAAx] field q d) :
    Γ ⊢[PRAAx] sum (moved toGroupBody G) (Tuple.total q d f) (pairT (Tuple.args q d f) y) ≐
      sum G (survivors q d f) y := by
  refine Prf.eqTrans (Prf.eqSymm (sum_eq (tuple_permutation f h) ?_))
    (sum_congr _ (tuple_total f h) (.eqRefl _))
  unfold reindexes
  ipra_enter [_hi] using [Tuple.subst_args,Tuple.subst_total,subst_inst2]
  exact (moved_at _ _ _ _ _).eqSymm

def groupProduct (F G H : PTm 2) (q p d f c x y z : PTm n) :=
  let rank := fun side => groupFactor side (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (var 0)
  Fm.all (lt (var 0) (Simultaneous.total (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)) ⟶
    inst2 F (var 0) (Syn.shift x) ≐ RationalArithmetic.multiply (Syn.shift c)
      (RationalArithmetic.multiply (inst2 G (rank false) (Syn.shift y)) (inst2 H (rank true) (Syn.shift z))))

ipra_subst groupProduct [Syn.shift_subst,Syn.subst_shift,subst_groupFactor,Simultaneous.subst_total,
  subst_inst2,subst_multiply]

theorem groupProduct_at (h : Γ ⊢[PRAAx] groupProduct F G H q p d f c x y z)
    (hi : Γ ⊢[PRAAx] lt i (Simultaneous.total q p d f)) :
    Γ ⊢[PRAAx] inst2 F i x ≐ RationalArithmetic.multiply c (RationalArithmetic.multiply
      (inst2 G (groupFactor false q p d f i) y) (inst2 H (groupFactor true q p d f i) z)) := by
  ipra_elim h at i with [hi] using [groupProduct,subst_groupFactor,Simultaneous.subst_total,
    subst_inst2,subst_multiply]

theorem moved_group (G : PTm 2) (q d f i y : PTm n) :
    Γ ⊢[PRAAx] inst2 (moved toGroupBody G) i (pairT (Tuple.args q d f) y) ≐
      inst2 G (toGroup q d f i) y :=
  (moved_at _ _ _ _ _).eqTrans (congrInst2 _ (toGroup_at _ _ _ _) (.eqRefl _))

theorem sum_groupProduct (hq : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] field p d)
    (h : Γ ⊢[PRAAx] groupProduct F G H q p d f c x y z) :
    Γ ⊢[PRAAx] sum F (Simultaneous.total q p d f) x ≐
      RationalArithmetic.multiply c (RationalArithmetic.multiply (sum G (survivors q d f) y) (sum H (survivors p d f) z)) := by
  have read : Γ ⊢[PRAAx] separated true F (scaledBody (moved toGroupBody G)) (moved toGroupBody H)
      q p d f x (pairT c (pairT (Tuple.args q d f) y)) (pairT (Tuple.args p d f) z) := by
    unfold separated
    ipra_enter [hi] with [h] using [Simultaneous.subst_total,subst_factorRank,subst_inst2,
      Tuple.subst_args,subst_multiply,subst_rationalEq,subst_groupProduct]
    refine rationalEq_of_eq (Prf.eqTrans ?_ (groupProduct_at h hi).eqSymm)
    refine (multiply_congr (scaled_term _ _ _ _) (moved_group _ _ _ _ _ _)).eqTrans ?_
    exact (multiply_associative _ _ _).eqTrans
      (multiply_congr (.eqRefl _) (multiply_congr (moved_group _ _ _ _ _ _) (.eqRefl _)))
  refine (sum_separated true hq.andE₁ hp.andE₁ read).eqTrans ?_
  refine (multiply_congr (sum_homogeneous _ _ _ _) (sum_toGroup _ _ _ hp)).eqTrans ?_
  exact (multiply_associative _ _ _).eqTrans
    (multiply_congr (.eqRefl _) (multiply_congr (sum_toGroup _ _ _ hq) (.eqRefl _)))

#print axioms sum_toGroup
#print axioms sum_groupProduct

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
