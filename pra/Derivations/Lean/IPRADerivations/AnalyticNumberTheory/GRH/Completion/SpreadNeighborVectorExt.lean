import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGenerator

/-! A reverse code is determined by the entries of its local rows.
This first step treats radix packing and both pivot searches,
including the case in which neither search finds a unit. -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborVectorExt

open_ipra
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed weighted_digit_body_at)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel)
open SpreadNeighborPivot (test test_at scan index)
open SpreadNeighborTag (choose divide divide_at)
open SpreadNeighborGenerator (position)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def agrees (v : PTm 2) (x y : PTm n) :=
  Fm.all (inst2 v (var 0) (Syn.shift x) ≐ inst2 v (var 0) (Syn.shift y))

ipra_subst agrees [Syn.subst_shift,Syn.shift_subst]

variable {v : PTm 2} {x y : PTm n}

theorem read (j : PTm n) (h : Γ ⊢[PRAAx] agrees v x y) :
    Γ ⊢[PRAAx] inst2 v j x ≐ inst2 v j y := by
  ipra_elim h at j using [agrees]

theorem digits (N b : PTm n) (h : Γ ⊢[PRAAx] agrees v x y) :
    Γ ⊢[PRAAx] packed v N x b ≐ packed v N y b := by
  apply sum_congr_bounded
  ipra_enter [hj] with [h] using [subst_agrees]
  ipra_rw [weighted_digit_body_at,weighted_digit_body_at,read (var 0) h]

theorem divided (p : PTm n) (h : Γ ⊢[PRAAx] agrees v x y) :
    Γ ⊢[PRAAx] agrees (divide v) (pairT p x) (pairT p y) := by
  ipra_enter with [h] using [subst_agrees]
  ipra_rw [divide_at,divide_at,read (var 0) h]

theorem test_eq (p i j : PTm n) (h : Γ ⊢[PRAAx] agrees v x y) :
    Γ ⊢[PRAAx] inst2 (test v) j (pairT i (pairT p x)) ≐
      inst2 (test v) j (pairT i (pairT p y)) := by
  ipra_rw [test_at,test_at,read (monus i j) h]

theorem scan_le (p i : PTm n) (h : Γ ⊢[PRAAx] agrees v x y) :
    Γ ⊢[PRAAx] le (scan v p i x) (scan v p i y) := by
  have a := Search.search_spec (Γ := Γ) (f := test v) (succ i) zero (pairT i (pairT p x))
  have b := Search.search_spec (Γ := Γ) (f := test v) (succ i) zero (pairT i (pairT p y))
  ipra_rcases lt_or_le (scan v p i y) (succ i) as hit | miss with [h,a,b]
  · exact (Search.search_found ((test_eq p i _ h).eqTrans (b.andE₂.andE₁.impE hit)) hit).andE₂.andE₂
  · exact le_trans a.andE₁ miss

theorem scan_eq (p i : PTm n) (h : Γ ⊢[PRAAx] agrees v x y) :
    Γ ⊢[PRAAx] scan v p i x ≐ scan v p i y :=
  le_antisymm (scan_le p i h) (scan_le p i (.allI h.allOpen.eqSymm))

theorem index_eq (p i : PTm n) (h : Γ ⊢[PRAAx] agrees v x y) :
    Γ ⊢[PRAAx] index v p i x ≐ index v p i y :=
  congrMonus (.eqRefl i) (scan_eq p i h)

theorem choose_eq (p i : PTm n) {a b c d : PTm n} (h : Γ ⊢[PRAAx] agrees v x y)
    (left : Γ ⊢[PRAAx] a ≐ b) (right : Γ ⊢[PRAAx] c ≐ d) :
    Γ ⊢[PRAAx] choose v p i x a c ≐ choose v p i y b d := by
  unfold choose
  ipra_rw [scan_eq p i h,left,right] using [sel]

theorem position_eq (p i : PTm n) (h : Γ ⊢[PRAAx] agrees v x y) :
    Γ ⊢[PRAAx] position v p i x ≐ position v p i y :=
  choose_eq p i h (index_eq p i h) (index_eq p i (divided p h))

#print axioms position_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborVectorExt
