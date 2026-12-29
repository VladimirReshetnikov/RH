import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleReductionProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalQuotientAction

/-! # A finite quotient of one-place matrix tuples

The two maps share parameters so that lifting supplies a section.
The quotient law for inverse left translation requires only divisibility. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 21600

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis.RationalCoordinateProjection (quotientMaps)
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded

variable {n : ℕ} {Γ : List (Fm PTm n)} {p Q m a i : PTm n}

def levelData (Q p m : PTm n) := pairT Q (pairT p m)

def lowerRank : PTm 2 :=
  tupleBase (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

def raiseRank : PTm 2 :=
  tupleBase (fstT (sndT (var 1))) (fstT (var 1)) (sndT (sndT (var 1))) (var 0)

ipra_subst levelData [subst_pairT]

theorem lowerRank_at (Q p m i : PTm n) :
    Γ ⊢[PRAAx] inst2 lowerRank i (levelData Q p m) ≐ tupleBase Q p m i := by
  unfold levelData
  ipra_eval! [lowerRank,subst_tupleBase]

theorem raiseRank_at (Q p m i : PTm n) :
    Γ ⊢[PRAAx] inst2 raiseRank i (levelData Q p m) ≐ tupleBase p Q m i := by
  unfold levelData
  ipra_eval! [raiseRank,subst_tupleBase]

theorem tupleBase_embeds (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] embeds raiseRank lowerRank (Tuple.total p m one) (Tuple.total (pw p a) m one)
      (levelData (pw p a) p m) := by
  unfold embeds
  ipra_enter [hi] with [hp,hm,ha] using [Tuple.subst_total,subst_levelData,subst_inst2]
  ipra_rw [raiseRank_at,lowerRank_at] using [subst_inst2]
  exact tupleBase_section hp hm ha hi

theorem tupleBase_quotient (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] dvd p Q)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total Q m one)) :
    Γ ⊢[PRAAx] quotientMaps lowerRank (Tuple.permutation true) (Tuple.permutation true)
      (Tuple.total Q m one) (Tuple.total p m one) (levelData Q p m)
      (pairT i (Tuple.args Q m one)) (pairT (tupleBase Q p m i) (Tuple.args p m one)) := by
  unfold quotientMaps
  ipra_enter [hj] with [hp,hQ,hm,hd,hi] using [Tuple.subst_total,Tuple.subst_args,subst_levelData,
    subst_tupleBase,subst_inst2,subst_pairT,dvd]
  ipra_scope j sh Δ shifting [p,Q,m,i]
  have b := lowerRank_at (Γ := Δ) Q' p' m' j
  have r := Tuple.permutation_at (Γ := Δ) true Q' m' one i' j
  refine .andI (lt_congr b.eqSymm (.eqRefl _) (tupleBase_read hp hQ hm hd hj).andE₁)
    (.andI (lt_congr r.eqSymm (.eqRefl _) (Tuple.move_lt true hQ hi hj)) ?_)
  exact ipra_chain [congrInst2 lowerRank r (.eqRefl _),lowerRank_at _ _ _ _,
    tupleBase_relative hp hQ hm hd hi hj,← Tuple.permutation_at true p' m' one (tupleBase Q' p' m' i') (tupleBase Q' p' m' j),
    ← congrInst2 (Tuple.permutation true) b (.eqRefl _)]

#print axioms lowerRank_at
#print axioms raiseRank_at
#print axioms tupleBase_embeds
#print axioms tupleBase_quotient

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
