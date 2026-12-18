import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.Analysis.Polynomials.Horner.MatrixTables.Adjacent

/-!
# Divided differences in the Horner table

At every stage the two neighboring entries in a column differ by the
entry to their right multiplied by the difference of the end nodes.
The bounded induction carries all columns at one fixed starting index.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra
open RationalBlockTriangular (matMul_zero_left matMul_zero_right)
open RationalCyclicAction (commutes subst_commutes)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_self)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A Y : PTm 2} {m N x y t i q : PTm n}

def commuting (Y : PTm 2) (m N y i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    commutes (inst2 Y (Syn.shift i) (Syn.shift y))
      (inst2 Y (Syn.shift i+var 0) (Syn.shift y)) (Syn.shift m))
ipra_subst commuting [subst_commutes,subst_inst2,Syn.subst_shift,Syn.shift_subst]

def adjacent (A Y : PTm 2) (m N x y t i q : PTm n) :=
  matEq (matMul (term A Y m N x y t i (succ q))
    (matSub (inst2 Y i y) (inst2 Y (i+q) y) m m) m m m)
    (matSub (term A Y m N x y t i q) (term A Y m N x y t (succ i) q) m m) m m
ipra_subst adjacent [subst_matEq,subst_matSub,subst_matMul,subst_inst2,subst_term]

private def columns (A Y : PTm 2) (m N x y t i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    adjacent A Y (Syn.shift m) (Syn.shift N) (Syn.shift x) (Syn.shift y)
      (Syn.shift t) (Syn.shift i) (var 0))
ipra_subst columns [subst_adjacent,Syn.subst_shift,Syn.shift_subst]

private theorem column_at (h : Γ ⊢[PRAAx] columns A Y m N x y t i) (hq : Γ ⊢[PRAAx] lt q N) :
    Γ ⊢[PRAAx] adjacent A Y m N x y t i q := by
  ipra_specialize h at q as d with [hq] using [columns,subst_adjacent]
  exact d

private theorem initial (A Y : PTm 2) (m x y : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (hq : Γ ⊢[PRAAx] lt q N) : Γ ⊢[PRAAx] adjacent A Y m N x y zero i q := by
  unfold adjacent
  ipra_rw [term_zero A Y m x y (le_of_lt hi) hq,
    term_zero A Y m x y (le_of_lt hi) (le_of_lt hq),term_zero A Y m x y hi (le_of_lt hq)]
    using [subst_matEq,subst_matMul,subst_matSub]
  exact matEq_trans (matMul_zero_left _ _ _ _) (matEq_symm (matSub_self _ _ _))

private theorem first (A Y : PTm 2) (m x y t : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] adjacent A Y m N x y (succ t) i zero := by
  unfold adjacent
  ipra_rw [add_zero,term_base A Y m x y t (le_of_lt hi),term_base A Y m x y t hi]
    using [subst_matEq,subst_matMul,subst_matSub,subst_inst2]
  exact matEq_trans (matMul_congr_right _ _ _ _ (matSub_self _ _ _))
    (matEq_trans (matMul_zero_right _ _ _ _) (matEq_symm (matSub_self _ _ _)))

private theorem higher (c : Γ ⊢[PRAAx] commuting Y m N y i)
    (hi : Γ ⊢[PRAAx] lt i N) (h : Γ ⊢[PRAAx] columns A Y m N x y t i)
    (hq : Γ ⊢[PRAAx] lt (succ q) N) : Γ ⊢[PRAAx] adjacent A Y m N x y (succ t) i (succ q) := by
  ipra_specialize c at (succ q) as d with [hq] using [commuting,subst_commutes,subst_inst2]
  have a : Γ ⊢[PRAAx] succ i + q ≐ i + succ q := by ipra_ring
  have b : Γ ⊢[PRAAx] lt q N := le_of_lt hq
  unfold adjacent
  ipra_rw [term_succ A Y m x y t (le_of_lt hi) hq,term_succ A Y m x y t (le_of_lt hi) b,
    term_succ A Y m x y t hi b,a] using [subst_matEq,subst_matMul,subst_matSub,
      RationalBlockTriangular.subst_matAdd,subst_inst2]
  exact update_difference d (column_at h b) (column_at h hq)

private theorem next (c : Γ ⊢[PRAAx] commuting Y m N y i)
    (hi : Γ ⊢[PRAAx] lt i N) (h : Γ ⊢[PRAAx] columns A Y m N x y t i)
    (hq : Γ ⊢[PRAAx] lt q N) : Γ ⊢[PRAAx] adjacent A Y m N x y (succ t) i q := by
  ipra_cases zero_or_succ q as [z,s] with [c,hi,h,hq]
  · ipra_rw [z] using [subst_adjacent]
    exact first _ _ _ _ _ _ hi
  · ipra_rw [s] using [subst_adjacent]
    exact higher c hi h (lt_congr s (.eqRefl _) hq)

private theorem next_columns (c : Γ ⊢[PRAAx] commuting Y m N y i)
    (hi : Γ ⊢[PRAAx] lt i N) (h : Γ ⊢[PRAAx] columns A Y m N x y t i) :
    Γ ⊢[PRAAx] columns A Y m N x y (succ t) i := by
  unfold columns
  ipra_enter [hq] with [hi,c,h] using [subst_adjacent,subst_columns,subst_commuting]
  exact next c hi h hq

private theorem all_columns (A : PTm 2) (x t : PTm n) (c : Γ ⊢[PRAAx] commuting Y m N y i)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] columns A Y m N x y t i := by
  ipra_binduct t using [subst_columns]
  · unfold columns
    ipra_enter [hq] with [hi] using [subst_adjacent]
    exact initial _ _ _ _ _ hi hq
  · ipra_step [ih] with [hi,c] using [subst_columns,subst_commuting]
    exact next_columns c hi ih

theorem term_adjacent (A : PTm 2) (x t : PTm n) (c : Γ ⊢[PRAAx] commuting Y m N y i)
    (hi : Γ ⊢[PRAAx] lt i N) (hq : Γ ⊢[PRAAx] lt q N) :
    Γ ⊢[PRAAx] adjacent A Y m N x y t i q :=
  column_at (all_columns A x t c hi) hq

#print axioms term_adjacent

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
