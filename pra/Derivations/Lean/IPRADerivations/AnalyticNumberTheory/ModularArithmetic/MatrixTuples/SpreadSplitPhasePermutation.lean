import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalFiberInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitPhasePacking

/-! # The phase ordering permutes the whole simultaneous sample

The middle components, upper tails and phases give a left inverse.
Both enumerations have the same finite length. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows.Labels

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open SpreadDualVolume (dimension subst_dimension)
open SpreadSingular (field subst_field)
open GaussianRationalPermutationSum (boundedRange inverseLaw contract subst_boundedRange subst_inverseLaw)
open RationalPermutationSum (right_of_left)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p r k f x : PTm n}

def args (q p r k f : PTm n) := pairT (pairT q p) (pairT (pairT r k) f)

def program (g : PTm 2 → PTm 2 → PTm 2 → PTm 2 → PTm 2 → PTm 2 → PTm 2) : PTm 2 :=
  let z := var 1
  let a := fstT z
  let b := fstT (sndT z)
  g (fstT a) (sndT a) (fstT b) (sndT b) (sndT (sndT z)) (var 0)

def order := program forward
def inverse := program restore

ipra_subst args

theorem order_at (q p r k f x : PTm n) :
    Γ ⊢[PRAAx] inst2 order x (args q p r k f) ≐ forward q p r k f x := by
  unfold args
  ipra_eval [order,program,subst_forward]

theorem inverse_at (q p r k f x : PTm n) :
    Γ ⊢[PRAAx] inst2 inverse x (args q p r k f) ≐ restore q p r k f x := by
  unfold args
  ipra_eval [inverse,program,subst_restore]

variable (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (hr : Γ ⊢[PRAAx] le one r) (hk : Γ ⊢[PRAAx] le one k) (hf : Γ ⊢[PRAAx] le one f)

include hq hp hr hk hf

theorem length_eq :
    Γ ⊢[PRAAx] size q r k f * size p r k f ≐ length q p r k f := by
  refine (congrMul (size_eq f hq hk) (size_eq f hp hk)).eqTrans ?_
  ipra_rw [(tails_mul q k hr hf).eqSymm,(tails_mul p k hr hf).eqSymm]
  unfold length repeats
  ipra_ring

theorem ordered (hx : Γ ⊢[PRAAx] lt x (length q p r k f)) :
    let z := args q p r k f
    Γ ⊢[PRAAx] lt (inst2 order x z) (length q p r k f) ⋏
      inst2 inverse (inst2 order x z) z ≐ x := by
  have e := rank_spec hq hp hr hk hf (valid hx)
  have b := order_at (Γ := Γ) q p r k f x
  refine .andI (lt_congr b.eqSymm (length_eq hq hp hr hk hf) e.andE₁) ?_
  exact (congrInst2 inverse b (.eqRefl _)).eqTrans
    ((inverse_at _ _ _ _ _ _).eqTrans (e.andE₂.eqTrans (index_read hx)))

theorem permutation :
    Γ ⊢[PRAAx] contract order inverse (length q p r k f) (args q p r k f) := by
  have a : Γ ⊢[PRAAx] boundedRange order (length q p r k f) (args q p r k f) := by
    unfold boundedRange
    ipra_enter [hi] with [hq,hp,hr,hk,hf] using [subst_length,subst_args,subst_inst2,subst_field,subst_dimension]
    exact (ordered hq hp hr hk hf hi).andE₁
  have b : Γ ⊢[PRAAx] inverseLaw order inverse (length q p r k f) (args q p r k f) := by
    unfold inverseLaw
    ipra_enter [hi] with [hq,hp,hr,hk,hf] using [subst_length,subst_args,subst_inst2,subst_field,subst_dimension]
    exact (ordered hq hp hr hk hf hi).andE₂
  refine .andI a (.andI ?_ (.andI b ?_))
  · unfold boundedRange
    ipra_enter [hi] with [a,b] using [subst_boundedRange,subst_inverseLaw,subst_inst2]
    exact (right_of_left a b hi).andE₁
  · unfold inverseLaw
    ipra_enter [hi] with [a,b] using [subst_boundedRange,subst_inverseLaw,subst_inst2]
    exact (right_of_left a b hi).andE₂

#print axioms length_eq
#print axioms ordered
#print axioms permutation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows.Labels
