import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitBesselMiddleSection

/-! # Coordinates on the retained tuples

A retained rank factors uniquely as the lift of its middle rank
times a strictly upper block tuple. This is a bijection of finite
sets and does not assume that the two subgroups commute. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open SpreadDualVolume (dimension upper subst_dimension)
open SpreadSingular (field)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r k f g i u : PTm n}

def assemble (q r k f i u : PTm n) :=
  Tuple.move false q (dimension r k) f (liftRank q r k f i) (pureIndex q r k f u)

def upperSlot (q r k f g : PTm n) :=
  pureSlot q r k f (Tuple.move true q (dimension r k) f
    (liftRank q r k f (middleRank q r k f g)) g)

ipra_subst assemble [Tuple.subst_move,subst_dimension,subst_liftRank,subst_pureIndex]
ipra_subst upperSlot [subst_pureSlot,Tuple.subst_move,subst_dimension,subst_liftRank,subst_middleRank]

theorem assemble_spec (e : Γ ⊢[PRAAx] field q (dimension r k)) (hk : Γ ⊢[PRAAx] le one k)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q k f)) (hu : Γ ⊢[PRAAx] lt u (pw q (upper r k*f))) :
    let g := assemble q r k f i u
    Γ ⊢[PRAAx] accepted q r k f g ⋏ middleRank q r k f g ≐ i ⋏ upperSlot q r k f g ≐ u := by
  intro g
  have hq := e.andE₁
  have a := lift_accepted r hq hk hi
  have b := pureIndex_spec e hu
  have pure := b.andE₂.andE₁
  have mid : Γ ⊢[PRAAx] middleRank q r k f g ≐ i := by
    unfold middleRank g assemble
    ipra_rw [middle_mul_pure hq hk a b.andE₁ pure,middle_lift r hq hk hi] using [Tuple.subst_index]
    exact Tuple.index_code hi
  refine .andI (accepted_move false hq a (accepted_of_pure hq b.andE₁ pure)) (.andI mid ?_)
  have back : Γ ⊢[PRAAx] Tuple.move true q (dimension r k) f (liftRank q r k f i) g ≐
      pureIndex q r k f u := Tuple.undo_move false hq a.andE₁ b.andE₁
  unfold upperSlot
  ipra_rw [mid,back] using [subst_pureSlot,Tuple.subst_move,subst_liftRank]
  exact b.andE₂.andE₂

theorem decompose (e : Γ ⊢[PRAAx] field q (dimension r k)) (hk : Γ ⊢[PRAAx] le one k)
    (a : Γ ⊢[PRAAx] accepted q r k f g) :
    let i := middleRank q r k f g
    let u := upperSlot q r k f g
    Γ ⊢[PRAAx] lt i (Tuple.total q k f) ⋏ lt u (pw q (upper r k*f)) ⋏
      assemble q r k f i u ≐ g := by
  intro i u
  have hq := e.andE₁
  have v := middle_read e hk a
  have l := lift_accepted r hq hk v.andE₁
  have b := relative_pure e hk l a ((middle_lift r hq hk v.andE₁).eqTrans v.andE₂)
  have w := Tuple.move_lt true hq l.andE₁ a.andE₁
  refine .andI v.andE₁ (.andI (slot_of_pure hq w b) ?_)
  unfold assemble u upperSlot
  ipra_rw [pureIndex_slot hq w b] using [Tuple.subst_move]
  exact Tuple.undo_move true hq l.andE₁ a.andE₁

#print axioms assemble_spec
#print axioms decompose

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows
