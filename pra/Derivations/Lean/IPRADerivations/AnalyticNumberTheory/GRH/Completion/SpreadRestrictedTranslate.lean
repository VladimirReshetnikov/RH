import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGreedyStack
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLiftedFrame
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapComposition

/-! Restrict a raw translate table to the signed ramified tensor
basis. Multiplication of the restricted table by any frame agrees
entrywise with the action of the raw table on the lifted frame. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRestrictedTranslate

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarDot scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalRightMapComposition (right_map_assoc_at)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadGreedyStack (datum subst_datum target)
open LeanProofs.IPRA.Analysis.SpreadTensorMatrix (matrix subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def params (c z f x : PTm n) := pairT c (pairT z (pairT f x))

def input (a v c z f x : PTm n) :=
  datum a (c*pw (succ z) f) v (c*pw z f) (params c z f x)

ipra_subst params
ipra_subst input

def restricted (T : PTm 3) : PTm 3 :=
  let y := sndT (var 2)
  let u := sndT (sndT (sndT (sndT y)))
  let d := fstT (sndT y)
  scalarDot (table T (target y) d (var 2))
    (matrix (fstT u) (fstT (sndT u)) (fstT (sndT (sndT u)))) d (var 0) (var 1)

theorem read (T : PTm 3) (a v c z f x g r j : PTm n) :
    let y := input a v c z f x
    let d := c*pw (succ z) f
    Γ ⊢[PRAAx] inst3 (restricted T) r j (pairT g y) ≐
      scalarDot (table T v d (pairT g y)) (matrix c z f) d r j := by
  intro y d
  ipra_eval [inst3,restricted,y,d,input,datum,params,target,subst_table,subst_matrix,subst_scalarDot]
  have hv := (SpreadGreedyStack.fields (Γ := Γ) a d v (c*pw z f) (params c z f x)).andE₂.andE₂.andE₁
  change Γ ⊢[PRAAx] target (input a v c z f x) ≐ v at hv
  ipra_rw [hv] using [subst_table,subst_scalarDot]

theorem transport (T : PTm 3) (a v c z f x g B k r j : PTm n)
    (hr : Γ ⊢[PRAAx] lt r v) (hj : Γ ⊢[PRAAx] lt j k) :
    let y := input a v c z f x
    let d := c*pw (succ z) f
    let s := c*pw z f
    Γ ⊢[PRAAx] scalarDot (table (restricted T) v s (pairT g y)) B s r j ≐
      scalarDot (table T v d (pairT g y)) (rightMap (matrix c z f) B d s k) d r j := by
  intro y d s
  let A := table T v d (pairT g y)
  refine Prf.eqTrans (t := scalarDot (rightMap A (matrix c z f) v d s) B s r j) ?_
    ((right_map_cell _ _ _ _ _ _ _ hr hj).eqSymm.eqTrans
      ((right_map_assoc_at A (matrix c z f) B v d s k r j hr hj).eqTrans
        (right_map_cell _ _ _ _ _ _ _ hr hj)))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hr] using [A,y,d,s,subst_table,subst_scalarData,subst_rightMap,subst_matrix,subst_input]
  have e := (table_lookup (restricted T) _ _ _ _ _ hr hi).eqTrans
    ((read T (Syn.shift a) (Syn.shift v) (Syn.shift c) (Syn.shift z) (Syn.shift f) (Syn.shift x) (Syn.shift g) _ _).eqTrans
      (right_map_cell _ _ _ _ _ _ _ hr hi).eqSymm)
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr e (.eqRefl _)).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

#print axioms transport

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRestrictedTranslate
