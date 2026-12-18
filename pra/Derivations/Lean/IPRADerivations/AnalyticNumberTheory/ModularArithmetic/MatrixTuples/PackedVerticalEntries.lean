import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedVertical

/-! # Entrywise access to the top and bottom of a split column -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit_prefix digit_quotient)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_fst pair_snd)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (coef_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m t N d i j k A F V : PTm n}

theorem top_index (hn : Γ ⊢[PRAAx] N ≐ m+t) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] lt i N :=
  lt_of_lt_of_le hi (le_congr (.eqRefl _) hn.eqSymm (le_add_right _ _))

theorem bottom_index (hn : Γ ⊢[PRAAx] N ≐ m+t) (hi : Γ ⊢[PRAAx] lt i t) :
    Γ ⊢[PRAAx] lt (m+i) N :=
  le_congr (add_succ _ _) hn.eqSymm (add_le_add_left _ hi)

theorem paired_top (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (h : Γ ⊢[PRAAx] column p N A k ≐ column p t V j * pw p m + column p m F j)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry p N A i k ≐ entry p m F i j := by
  have a := (congrAp2 remF h (.eqRefl _)).eqTrans
    (pair_snd (Common.pos_of_one_le (pw_one_le hp m)) (column_lt m F j hp))
  refine (entry_digit _ _ hp (top_index hn hi)).eqTrans (Prf.eqTrans ?_ (entry_digit _ _ hp hi).eqSymm)
  exact (digit_prefix _ hp hi).eqSymm.eqTrans (coef_congr (.eqRefl _) a (.eqRefl _))

theorem paired_bottom (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (h : Γ ⊢[PRAAx] column p N A k ≐ column p t V j * pw p m + column p m F j)
    (hi : Γ ⊢[PRAAx] lt i t) :
    Γ ⊢[PRAAx] entry p N A (m+i) k ≐ entry p t V i j := by
  have a := (congrAp2 quoF h (.eqRefl _)).eqTrans
    (pair_fst (Common.pos_of_one_le (pw_one_le hp m)) (column_lt m F j hp))
  refine (entry_digit _ _ hp (bottom_index hn hi)).eqTrans (Prf.eqTrans ?_ (entry_digit _ _ hp hi).eqSymm)
  exact (digit_quotient _ _ _ hp).eqSymm.eqTrans (coef_congr (.eqRefl _) a (.eqRefl _))

theorem vertical_top (F V : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry p N (vertical p m t d F V) i j ≐ entry p m F i j :=
  paired_top hp hn (vertical_column F V hp hn hj) hi

theorem vertical_bottom (F V : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (hi : Γ ⊢[PRAAx] lt i t) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry p N (vertical p m t d F V) (m+i) j ≐ entry p t V i j :=
  paired_bottom hp hn (vertical_column F V hp hn hj) hi

#print axioms vertical_top
#print axioms vertical_bottom

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
