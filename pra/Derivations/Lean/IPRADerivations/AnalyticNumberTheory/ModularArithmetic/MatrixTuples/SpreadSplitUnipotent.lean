import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitBesselSubgroup

/-! # The strictly upper block subgroup of the split samples

Here the entire middle square is fixed to the identity. The allowed
positions are exactly the strict upper blocks numbered by blockIndex. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Tuple.Fixed (pattern barrier subst_barrier)
open SpreadDualVolume (upper dimension subst_upper subst_dimension)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r k f g h i j t : PTm n}

def strict (r k i j : PTm n) :=
  lt i j ⋏ (lt i r ⋎ le (rightStart r k) j)

def pureMask : PTm 3 :=
  let r := fstT (var 2)
  let k := sndT (var 2)
  eqb (blockIndex r k (var 0) (var 1)) (upper r k)

def pureKeep : PTm 2 := Tuple.Fixed.filter pureMask

def pure (q r k f g : PTm n) := neg (inst2 pureKeep g (params q r k f) ≐ zero)

ipra_subst strict [subst_rightStart]
ipra_subst pure [subst_params]

theorem pureMask_at (r k i j : PTm n) :
    Γ ⊢[PRAAx] inst3 pureMask i j (pairT r k) ≐ eqb (blockIndex r k i j) (upper r k) := by
  ipra_eval [pureMask,subst_eqb,subst_blockIndex,subst_upper]

theorem strict_of_ne (h : Γ ⊢[PRAAx] neg (blockIndex r k i j ≐ upper r k)) :
    Γ ⊢[PRAAx] strict r k i j := by
  ipra_cases (lt_or_le i j) as [up,down] with [h]
  · refine .andI up ?_
    ipra_cases (lt_or_le i r) as [first,later] with [h,up]
    · exact .orI₁ first
    ipra_cases (lt_or_le j (rightStart r k)) as [mid,last] with [h,up,later]
    · exact .botE _ (h.impE (index_middle _ _ _ _ up later mid))
    exact .orI₂ last
  exact .botE _ (h.impE (index_below _ _ _ _ down))

theorem strict_lt (hj : Γ ⊢[PRAAx] lt j (dimension r k)) (u : Γ ⊢[PRAAx] strict r k i j) :
    Γ ⊢[PRAAx] lt (blockIndex r k i j) (upper r k) := by
  ipra_cases (lt_or_le i r) as [first,later] with [hj,u]
  · exact (first_entry _ _ _ _ u.andE₁ first hj).andE₁
  refine (last_entry _ _ _ _ u.andE₁ later ?_ hj).andE₁
  ipra_cases u.andE₂ as [first,last] with [later]
  · exact lt_irrefl _ _ (le_trans first later)
  exact last

theorem strict_trans (a : Γ ⊢[PRAAx] strict r k i t) (b : Γ ⊢[PRAAx] strict r k t j) :
    Γ ⊢[PRAAx] strict r k i j := by
  refine .andI (lt_of_lt_of_le a.andE₁ (le_of_lt b.andE₁)) ?_
  ipra_cases a.andE₂ as [first,last] with [b]
  · exact .orI₁ first
  exact .orI₂ (le_trans last (le_of_lt b.andE₁))

private theorem pure_path (hj : Γ ⊢[PRAAx] lt j (dimension r k))
    (h : Γ ⊢[PRAAx] blockIndex r k i j ≐ upper r k) (t : PTm n) :
    Γ ⊢[PRAAx] (inst3 pureMask i t (pairT r k) ≐ one) ⋎
      (inst3 pureMask t j (pairT r k) ≐ one) := by
  ipra_cases (eq_or_ne (blockIndex r k i t) (upper r k)) as [left,u] with [hj,h]
  · exact .orI₁ ((pureMask_at _ _ _ _).eqTrans (eqb_of_eq left))
  ipra_cases (eq_or_ne (blockIndex r k t j) (upper r k)) as [right,v] with [hj,h,u]
  · exact .orI₂ ((pureMask_at _ _ _ _).eqTrans (eqb_of_eq right))
  exact .botE _ ((Common.ne_of_lt (strict_lt hj (strict_trans (strict_of_ne u) (strict_of_ne v)))).impE h)

private theorem pure_entry (i : PTm n) (hj : Γ ⊢[PRAAx] lt j (dimension r k)) :
    Γ ⊢[PRAAx] (inst3 pureMask i j (pairT r k) ≐ zero) ⋎
      ((inst3 pureMask i j (pairT r k) ≐ one) ⋏ barrier pureMask (dimension r k) (pairT r k) i j) := by
  ipra_cases (eq_or_ne (blockIndex r k i j) (upper r k)) as [stop,free] with [hj]
  · refine .orI₂ (.andI ((pureMask_at _ _ _ _).eqTrans (eqb_of_eq stop)) ?_)
    unfold barrier
    ipra_enter [_ht] with [hj,stop] using [subst_blockIndex,subst_upper,subst_dimension]
    exact pure_path hj stop _
  exact .orI₁ ((pureMask_at _ _ _ _).eqTrans (eqb_of_ne free))

theorem pure_pattern (r k : PTm n) :
    Γ ⊢[PRAAx] pattern pureMask (dimension r k) (pairT r k) := by
  unfold pattern
  ipra_enter [] using [subst_dimension,subst_barrier]
  ipra_enter [_hi,hj] using [subst_dimension,subst_barrier]
  exact pure_entry _ hj

theorem pure_zero (r k f : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] pure q r k f zero :=
  Tuple.Fixed.filter_zero pureMask (dimension r k) f (pairT r k) hq

theorem pure_mul (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total q (dimension r k) f))
    (hh : Γ ⊢[PRAAx] lt h (Tuple.total q (dimension r k) f))
    (a : Γ ⊢[PRAAx] pure q r k f g) (b : Γ ⊢[PRAAx] pure q r k f h) :
    Γ ⊢[PRAAx] pure q r k f (Tuple.move false q (dimension r k) f g h) :=
  Tuple.Fixed.filter_mul hq hg hh (pure_pattern r k) a b

theorem pure_relative (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total q (dimension r k) f))
    (hh : Γ ⊢[PRAAx] lt h (Tuple.total q (dimension r k) f))
    (a : Γ ⊢[PRAAx] pure q r k f g) (b : Γ ⊢[PRAAx] pure q r k f h) :
    Γ ⊢[PRAAx] pure q r k f (Tuple.move true q (dimension r k) f g h) :=
  Tuple.Fixed.filter_relative hq hg hh (pure_pattern r k) a b

theorem pure_inverse (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total q (dimension r k) f)) (a : Γ ⊢[PRAAx] pure q r k f g) :
    Γ ⊢[PRAAx] pure q r k f (Tuple.move true q (dimension r k) f g zero) :=
  pure_relative hq hg (Tuple.total_pos _ _ hq) a (pure_zero _ _ _ hq)

#print axioms pure_zero
#print axioms pure_mul
#print axioms pure_relative
#print axioms pure_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows
