import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitBesselMiddleProduct

/-! # A section of the Bessel middle projection

Extend a tuple of invertible middle matrices by the identity outside
the middle square. This gives a retained rank with the prescribed
projection, without searching for a representative. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open SpreadDualVolume (dimension subst_dimension)
open SpreadSingular (field insertSquare subst_insertSquare insert_outside insert_valid
  slice_insert subst_slice within_cases entry_cell belongs_of_valid)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r k f g l i j : PTm n}

def middleRank (q r k f g : PTm n) := Tuple.index q k f (middle q r k f g)

def liftRank (q r k f i : PTm n) :=
  Tuple.index q (dimension r k) f
    (insertSquare q (dimension r k) f (succ r) k (Tuple.code q k f i))

ipra_subst middleRank [Tuple.subst_index,subst_middle]
ipra_subst liftRank [Tuple.subst_index,subst_insertSquare,subst_dimension,Tuple.subst_code]

theorem middle_read (e : Γ ⊢[PRAAx] field q (dimension r k))
    (hk : Γ ⊢[PRAAx] le one k) (a : Γ ⊢[PRAAx] accepted q r k f g) :
    Γ ⊢[PRAAx] lt (middleRank q r k f g) (Tuple.total q k f) ⋏
      Tuple.code q k f (middleRank q r k f g) ≐ middle q r k f g :=
  let v := middle_valid e hk a
  .andI (Tuple.index_lt e.andE₁ v) (Tuple.code_index e.andE₁ v)

theorem lift_code (r : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hk : Γ ⊢[PRAAx] le one k) (hi : Γ ⊢[PRAAx] lt i (Tuple.total q k f)) :
    Γ ⊢[PRAAx] Tuple.code q (dimension r k) f (liftRank q r k f i) ≐
      insertSquare q (dimension r k) f (succ r) k (Tuple.code q k f i) :=
  Tuple.code_index hq (insert_valid hq hk (middle_fits _ _) (Tuple.code_valid hi))

private theorem insert_fields {M : PTm 3} {z a k d : PTm n}
    (A : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hl : Γ ⊢[PRAAx] lt l f) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d)
    (out : Γ ⊢[PRAAx] (lt i a ⋎ le (a+k) i) ⋎ (lt j a ⋎ le (a+k) j)) :
    Γ ⊢[PRAAx] Tuple.Fixed.field M q d z (insertSquare q d f a k A) l i j ≐
      Tuple.Fixed.field M q d z (Tuple.origin q d f) l i j := by
  dsimp only [Tuple.Fixed.field]
  refine congrMul (.eqRefl _) ?_
  ipra_rw [Tuple.origin_get _ hq hl] using [Combinatorics.WeightedTests.ResiduePivot.subst_digit]
  exact (entry_cell _ _ _ _ _).eqTrans ((insert_outside A hq hl hi hj out).eqTrans
    (entry_identity hq hi hj).eqSymm)

theorem lift_accepted (r : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hk : Γ ⊢[PRAAx] le one k) (hi : Γ ⊢[PRAAx] lt i (Tuple.total q k f)) :
    Γ ⊢[PRAAx] accepted q r k f (liftRank q r k f i) := by
  refine .andI (Tuple.index_lt hq (insert_valid hq hk (middle_fits _ _) (Tuple.code_valid hi))) ?_
  unfold keep params
  apply Tuple.Fixed.filter_of_agrees
  ipra_rw [lift_code r hq hk hi] using [Tuple.Fixed.subst_agrees]
  unfold Tuple.Fixed.agrees Tuple.Fixed.slot Tuple.Fixed.row
  ipra_enter [hl,hu,hv] with [hq] using [subst_dimension,Tuple.Fixed.subst_field,
    Tuple.subst_code,Tuple.subst_origin,subst_insertSquare]
  let R := Syn.shift (Syn.shift (Syn.shift r))
  let K := Syn.shift (Syn.shift (Syn.shift k))
  ipra_cases within_cases (succ R) K (var 1) as [u,o] with [hq,hl,hu,hv]
  · ipra_cases within_cases (succ R) K (var 0) as [v,y] with [hq,hl,hu,hv,u]
    · have hit := (mask_at _ _ _ _).eqTrans
        (free_middle u.andE₁ (middle_upper u) v.andE₁ (middle_upper v))
      unfold Tuple.Fixed.field
      exact ((congrMul hit (.eqRefl _)).eqTrans (zero_mul _)).eqTrans
        ((congrMul hit (.eqRefl _)).eqTrans (zero_mul _)).eqSymm
    exact insert_fields _ hq hl hu hv (.orI₂ y)
  exact insert_fields _ hq hl hu hv (.orI₁ o)

theorem middle_lift (r : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hk : Γ ⊢[PRAAx] le one k) (hi : Γ ⊢[PRAAx] lt i (Tuple.total q k f)) :
    Γ ⊢[PRAAx] middle q r k f (liftRank q r k f i) ≐ Tuple.code q k f i := by
  unfold middle
  ipra_rw [lift_code r hq hk hi] using [subst_slice]
  exact slice_insert hq hk (middle_fits _ _) (belongs_of_valid hq (Tuple.code_valid hi)).andE₁

#print axioms lift_accepted
#print axioms middle_lift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows
