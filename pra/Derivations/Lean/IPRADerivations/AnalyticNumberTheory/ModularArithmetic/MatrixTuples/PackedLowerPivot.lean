import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedUnitLower

/-! # A bounded test for a row of a lower unitriangular matrix -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.BoundedReflection (allB all_intro all_elim one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d T i j : PTm n}

private def pivotBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  let i := sndT b
  eqb (entry (fstT a) (sndT a) (fstT b) i (i + var 0)) (eqb (i + var 0) i)

def lowerPivot (p d T i : PTm n) := allB pivotBody (monus d i) (pairT (pairT p d) (pairT T i))

ipra_subst lowerPivot [allB]

private theorem pivotBody_at (p d T i k : PTm n) :
    Γ ⊢[PRAAx] inst2 pivotBody k (pairT (pairT p d) (pairT T i)) ≐
      eqb (entry p d T i (i+k)) (eqb (i+k) i) := by
  ipra_eval [pivotBody,subst_entry]

theorem lowerPivot_at (h : Γ ⊢[PRAAx] lowerPivot p d T i ≐ one)
    (leij : Γ ⊢[PRAAx] le i j) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry p d T i j ≐ eqb j i := by
  have a : Γ ⊢[PRAAx] lt (monus j i) (monus d i) := by
    ipra_le! with [hj,eq_add_of_le leij,eq_add_of_le (le_trans leij (le_of_lt hj))]
  have b := all_elim pivotBody h a
  ipra_rw [pivotBody_at,← eq_add_of_le leij] at b using [subst_entry]
  exact eq_of_eqb_ne b

private theorem add_lt_of_offset {k : PTm n} (hi : Γ ⊢[PRAAx] lt i d)
    (hk : Γ ⊢[PRAAx] lt k (monus d i)) : Γ ⊢[PRAAx] lt (i+k) d := by
  ipra_le! with [hk,eq_add_of_le (le_of_lt hi)]

def pivotDigits (p d T i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶ le (Syn.shift i) (var 0) ⟶
      entry (Syn.shift p) (Syn.shift d) (Syn.shift T) (Syn.shift i) (var 0) ≐ eqb (var 0) (Syn.shift i))

ipra_subst pivotDigits [Syn.subst_shift,Syn.shift_subst,subst_entry]

private theorem pivot_offset {k : PTm n} (h : Γ ⊢[PRAAx] pivotDigits p d T i)
    (a : Γ ⊢[PRAAx] lt (i+k) d) :
    Γ ⊢[PRAAx] entry p d T i (i+k) ≐ eqb (i+k) i := by
  ipra_elim h at (i+k) with [a,le_add_right i k] using [pivotDigits,subst_entry]

theorem lowerPivot_intro (hi : Γ ⊢[PRAAx] lt i d)
    (h : Γ ⊢[PRAAx] pivotDigits p d T i) :
    Γ ⊢[PRAAx] lowerPivot p d T i ≐ one := by
  refine all_intro _ ?_
  ipra_enter [hk] with [hi,h] using [subst_pivotDigits]
  have b := pivot_offset h (add_lt_of_offset hi hk)
  ipra_rw [pivotBody_at,b,eqb_of_eq (.eqRefl _)] using [subst_entry]
  exact .impI (one_ne_zero _ .hyp0)

#print axioms lowerPivot_at
#print axioms lowerPivot_intro

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
