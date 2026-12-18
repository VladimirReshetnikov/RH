import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularSliceUnit
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitUnipotentCount

/-! # The free middle square in a Bessel sample

The mask enforces triangularity on the interval [r+1,r+1+k).
A retained tuple is pure precisely when this square is the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding identity subst_identity
open SpreadDualVolume (dimension upper subst_dimension subst_upper)
open SpreadSingular (within excluded upperAt within_cases within_add offset_lt excluded_lt
  subst_excluded subst_within cell subst_cell entry_cell slice subst_slice slice_lt slice_inside
  slice_cell cells_ext cellsAgree identity subst_identity identity_lt identity_cell eqb_offset eqb_unoffset)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r k f i j l g : PTm n}

def middle (q r k f g : PTm n) :=
  slice q (dimension r k) f (succ r) k (Tuple.code q (dimension r k) f g)

ipra_subst middle [subst_slice,subst_dimension,Tuple.subst_code]

theorem middle_fits (r k : PTm n) : Γ ⊢[PRAAx] le (succ r+k) (dimension r k) := by
  ipra_le! using [dimension]

theorem middle_upper (u : Γ ⊢[PRAAx] within (succ r) k i) :
    Γ ⊢[PRAAx] lt i (rightStart r k) :=
  lt_congr (.eqRefl _) (succ_add _ _) u.andE₂

theorem extra_off (o : Γ ⊢[PRAAx] lt i (succ r) ⋎ le (succ r+k) i) :
    Γ ⊢[PRAAx] extra r k i ≐ zero := by
  apply extra_outside
  ipra_cases o as [left,right]
  · exact .orI₁ (by ipra_le! with [left])
  exact .orI₂ (le_congr (succ_add _ _) (.eqRefl _) right)

theorem off_square_locked (h : Γ ⊢[PRAAx] blockIndex r k i j ≐ upper r k)
    (o : Γ ⊢[PRAAx] (lt i (succ r) ⋎ le (succ r+k) i) ⋎ (lt j (succ r) ⋎ le (succ r+k) j)) :
    Γ ⊢[PRAAx] locked r k i j ≐ one := by
  apply locked_at h
  ipra_cases o as [left,right]
  · exact (congrMul (extra_off left) (.eqRefl _)).eqTrans (zero_mul _)
  exact (congrMul (.eqRefl _) (extra_off right)).eqTrans (mul_zero _)

theorem kept_cell (hq : Γ ⊢[PRAAx] le two q)
    (h : Γ ⊢[PRAAx] neg (inst2 keep g (params q r k f) ≐ zero))
    (hl : Γ ⊢[PRAAx] lt l f) (hi : Γ ⊢[PRAAx] lt i (dimension r k))
    (hj : Γ ⊢[PRAAx] lt j (dimension r k)) (e : Γ ⊢[PRAAx] locked r k i j ≐ one) :
    Γ ⊢[PRAAx] cell q (dimension r k) (Tuple.code q (dimension r k) f g) l i j ≐ eqb i j :=
  (entry_cell _ _ _ _ _).eqSymm.eqTrans ((Tuple.Fixed.fixed_entry hq h hl hi hj
    ((mask_at _ _ _ _).eqTrans e)).eqTrans (entry_identity hq hi hj))

theorem kept_upper (hq : Γ ⊢[PRAAx] le two q)
    (h : Γ ⊢[PRAAx] neg (inst2 keep g (params q r k f) ≐ zero)) :
    let d := dimension r k
    Γ ⊢[PRAAx] upperAt q d f (succ r) k (Tuple.code q d f g) := by
  dsimp only [upperAt]
  ipra_enter [hl,hi,hj,e] with [hq,h] using [subst_params,subst_inst2,subst_excluded,subst_cell,
    Tuple.subst_code,subst_dimension]
  have lower := excluded_lt e
  refine (kept_cell hq h hl hi hj (off_square_locked (index_below _ _ _ _ (le_of_lt lower)) ?_)).eqTrans
    (eqb_of_ne (Order.ne_symm (Common.ne_of_lt lower)))
  ipra_cases e as [u,v]
  · exact .orI₂ (.orI₁ u.andE₂)
  exact .orI₁ (.orI₂ v.andE₂)

theorem middle_index (u : Γ ⊢[PRAAx] within (succ r) k i)
    (v : Γ ⊢[PRAAx] within (succ r) k j) :
    Γ ⊢[PRAAx] blockIndex r k i j ≐ upper r k := by
  ipra_cases lt_or_le i j as [up,down] with [u,v]
  · exact index_middle _ _ _ _ up (le_of_lt u.andE₁) (middle_upper v)
  exact index_below _ _ _ _ down

theorem middle_of_pure (hq : Γ ⊢[PRAAx] le two q) (hk : Γ ⊢[PRAAx] le one k)
    (h : Γ ⊢[PRAAx] pure q r k f g) :
    Γ ⊢[PRAAx] middle q r k f g ≐ identity q k f := by
  have fit := middle_fits (Γ := Γ) r k
  have a := word_of_pure hq h
  refine cells_ext hq hk (slice_lt _ _ _ _ hq hk) (identity_lt _ _ _ hq hk) ?_
  unfold cellsAgree
  ipra_enter [hl,hi,hj] with [hq,a,fit] using [subst_pureWord,subst_cell,Tuple.subst_code,subst_slice,
    subst_dimension,subst_identity]
  refine (slice_cell _ _ _ hq hl hi hj).eqTrans ((pure_cell a hl (offset_lt fit hi)
    (offset_lt fit hj) (middle_index (within_add _ hi) (within_add _ hj))).eqTrans ?_)
  exact (eqb_offset _ _ _).eqTrans (identity_cell _ _ _ _ _ _ hq hl hi hj).eqSymm

theorem pure_of_middle (hq : Γ ⊢[PRAAx] le two q)
    (h : Γ ⊢[PRAAx] neg (inst2 keep g (params q r k f) ≐ zero))
    (m : Γ ⊢[PRAAx] middle q r k f g ≐ identity q k f) :
    Γ ⊢[PRAAx] pure q r k f g := by
  apply pure_of_word hq
  unfold middle at m
  dsimp only [pureWord]
  ipra_enter [hl,hi,hj,e] with [hq,h,m] using [subst_params,subst_inst2,subst_cell,subst_slice,
    Tuple.subst_code,subst_dimension,subst_upper,subst_blockIndex,subst_eqb,subst_identity]
  let R := Syn.shift (Syn.shift (Syn.shift r))
  let K := Syn.shift (Syn.shift (Syn.shift k))
  ipra_cases within_cases (succ R) K (var 1) as [u,o] with [hq,h,m,hl,hi,hj,e]
  · ipra_cases within_cases (succ R) K (var 0) as [v,y] with [hq,h,m,hl,hi,hj,e,u]
    · refine (slice_inside _ _ hq hl u v).eqSymm.eqTrans ?_
      ipra_rw [m] using [subst_cell]
      exact (identity_cell _ _ _ _ _ _ hq hl (SpreadSingular.unoffset_lt u)
        (SpreadSingular.unoffset_lt v)).eqTrans (eqb_unoffset u v)
    exact kept_cell hq h hl hi hj (off_square_locked e (.orI₂ y))
  exact kept_cell hq h hl hi hj (off_square_locked e (.orI₁ o))

#print axioms kept_upper
#print axioms middle_of_pure
#print axioms pure_of_middle

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows
