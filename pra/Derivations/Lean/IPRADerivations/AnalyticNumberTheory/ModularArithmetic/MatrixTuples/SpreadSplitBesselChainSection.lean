import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularSliceSupport
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitBesselMiddleSection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitUnipotentPhase

/-! # The middle section fixes the chain functional

In block order the extra middle coordinates lie strictly between r
and the right chain. They correspond to indices beyond the last
chain position in the ordering used for its edge matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 24500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open SpreadDualVolume (dimension subst_dimension)
open SpreadKrylov (cut_before cut_after)
open SpreadSingular
  (within subst_within avoidsBlock subst_cell insert_left_fixed insert_right_fixed pair_congr trace_congr
   product_assoc product_congr code_product cyclic build_lt)
open SpreadSplit.Dilation (chain_value)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r k f i j g h : PTm n}

private theorem extra_high (u : Γ ⊢[PRAAx] within (succ r) k i) :
    Γ ⊢[PRAAx] lt (r+r) (fromBlock r k i) := by
  have e : Γ ⊢[PRAAx] fromBlock r k i ≐ i+r := by
    unfold fromBlock
    exact (cut_after _ _ u.andE₁).eqTrans (cut_before _ _ (by ipra_le! with [u.andE₂] using [rightStart]))
  ipra_le! with [e,u.andE₁]

private theorem extra_blank (u : Γ ⊢[PRAAx] within (succ r) k i ⋎ within (succ r) k j) :
    Γ ⊢[PRAAx] edge r (fromBlock r k i) (fromBlock r k j) ≐ zero := by
  unfold edge
  ipra_cases lt_or_le (fromBlock r k j) (r+r) as [small,large] with [u]
  · refine (cut_before _ _ small).eqTrans (eqb_of_ne ?_)
    ipra_cases u as [left,right] with [small]
    · exact Common.ne_of_lt (lt_of_le_of_lt small (extra_high left))
    exact lt_irrefl _ _ (lt_of_lt_of_le (extra_high right) (le_of_lt small))
  exact cut_after _ _ large

theorem chain_avoids (r k f : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] avoidsBlock q (dimension r k) f (succ r) k (chainForm q r k f) := by
  unfold avoidsBlock
  ipra_enter [hl,hi,hj,u] with [hq] using [subst_dimension,subst_chainForm,subst_within,subst_cell]
  exact (chain_value _ _ _ _ _ _ _ hq hl hi hj).eqTrans (extra_blank u)

theorem phase_section (hq : Γ ⊢[PRAAx] le two q) (hk : Γ ⊢[PRAAx] le one k)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q k f))
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total q (dimension r k) f))
    (hh : Γ ⊢[PRAAx] lt h (Tuple.total q (dimension r k) f))
    (a : Γ ⊢[PRAAx] pure q r k f g) (b : Γ ⊢[PRAAx] pure q r k f h)
    (e : let t := liftRank q r k f i
      Γ ⊢[PRAAx] Tuple.move false q (dimension r k) f t g ≐ Tuple.move false q (dimension r k) f h t) :
    Γ ⊢[PRAAx] rankPhase q r k f g ≐ rankPhase q r k f h := by
  let d := dimension r k
  let T := Tuple.code q k f i
  let B := chainForm q r k f
  have hd : Γ ⊢[PRAAx] le one d := by ipra_le! using [d,dimension]
  have ht := (lift_accepted r hq hk hi).andE₁
  have read {x y : PTm n} (hx : Γ ⊢[PRAAx] lt x (Tuple.total q d f))
      (hy : Γ ⊢[PRAAx] lt y (Tuple.total q d f)) :=
    (Tuple.code_move false hq hx hy).eqTrans (code_product hq hd (Tuple.code_valid hx) (Tuple.code_valid hy))
  have eq := (read ht hg).eqSymm.eqTrans
    ((show Γ ⊢[PRAAx] Tuple.code q d f _ ≐ Tuple.code q d f _ by
      dsimp only at e
      ipra_rw [e] using [Tuple.subst_code]).eqTrans (read hh ht))
  have fixed := chain_avoids r k f hq
  have left := insert_left_fixed T hq hd (build_lt _ _ _ _ _ hq hd) fixed
  have right := insert_right_fixed T hq hd (build_lt _ _ _ _ _ hq hd) fixed
  have lift := lift_code r hq hk hi
  have eq' := (product_congr q d f lift.eqSymm (.eqRefl _)).eqTrans
    (eq.eqTrans (product_congr q d f (.eqRefl _) lift))
  refine (phase_pair hq hg a).eqTrans (Prf.eqTrans ?_ (phase_pair hq hh b).eqSymm)
  refine (pair_congr _ _ _ right.eqSymm (.eqRefl _)).eqTrans ?_
  refine (trace_congr _ _ _ (product_assoc _ _ _ _ _ _ hq hd)).eqTrans
    ((pair_congr _ _ _ (.eqRefl B) eq').eqTrans ?_)
  refine (trace_congr _ _ _ (product_assoc _ _ _ _ _ _ hq hd).eqSymm).eqTrans
    ((cyclic _ _ _ _ _ hq).eqTrans ?_)
  exact (trace_congr _ _ _ (product_assoc _ _ _ _ _ _ hq hd).eqSymm).eqTrans
    (pair_congr _ _ _ left (.eqRefl _))

#print axioms chain_avoids
#print axioms phase_section

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows
