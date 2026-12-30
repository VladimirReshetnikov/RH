import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.GaussianInitialMinor
import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.GaussianIncreasingDisplacement

/-! # The unique increasing word of displacement zero

Encode the identity selector directly in the ambient radix. Its
existence requires N ≤ b, including the empty selection. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMinorProjection

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.FiniteSetExponential (code code_lt ev_curry_of_lt)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open TerminalRowIncreasing (increasingRows increasingFrom)
open TerminalRowMultiplicity (digitRows digit_rows_at)
open GaussianInitialMinor (initialColumns initial_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P b N s i : PTm n}

theorem initial_of_zero (inc : Γ ⊢[PRAAx] increasingRows P N)
    (hz : Γ ⊢[PRAAx] displacement P N ≐ zero) : Γ ⊢[PRAAx] initialColumns P N := by
  unfold initialColumns
  ipra_enter [hi] with [inc,hz]
  have off := sum_zero_elim offset hz hi
  rw [offset_at] at off
  exact le_antisymm off (index_le_entry inc hi)

theorem zero_of_initial (h : Γ ⊢[PRAAx] initialColumns P N) :
    Γ ⊢[PRAAx] displacement P N ≐ zero := by
  refine sum_zero_of_bounded offset P N ?_
  ipra_enter [hi] with [h]
  rw [offset_at]
  exact Order.le_of_eq (initial_at _ _ _ h hi)

theorem increasing_of_initial (h : Γ ⊢[PRAAx] initialColumns P N) :
    Γ ⊢[PRAAx] increasingRows P N := by
  unfold increasingRows increasingFrom
  ipra_enter [hi,hj] with [h]
  exact lt_congr (initial_at _ _ _ h (lt_of_le_of_lt (le_of_lt hj) hi)).eqSymm
    (initial_at _ _ _ h hi).eqSymm hj

def firstWord (b N : PTm n) : PTm n := code (var 0) N b zero
ipra_subst firstWord [subst_ap2,subst_pairT]

theorem first_word_lt (N : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] lt (firstWord b N) (pw b N) :=
  code_lt _ (Common.pos_of_one_le hb) N zero

theorem first_digit (hb : Γ ⊢[PRAAx] le one b)
    (fit : Γ ⊢[PRAAx] le N b) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] digit b (firstWord b N) i ≐ i := by
  have lt' : Γ ⊢[PRAAx] lt (inst2 (var 0 : PTm 2) i zero) b := by
    simpa [inst2] using lt_of_lt_of_le hi fit
  have read := ev_curry_of_lt (var 0) (Common.pos_of_one_le hb) hi lt'
  simp only [inst2,Syn.subst_var,Matrix.cons_val_zero] at read
  exact read

theorem first_initial (hb : Γ ⊢[PRAAx] le one b) (fit : Γ ⊢[PRAAx] le N b) :
    Γ ⊢[PRAAx] initialColumns (digitRows b N (firstWord b N)) N := by
  unfold initialColumns
  ipra_enter [hi] with [hb,fit]
  exact (digit_rows_at _ _ hi).eqTrans (first_digit hb fit hi)

theorem first_of_zero (hb : Γ ⊢[PRAAx] le one b) (fit : Γ ⊢[PRAAx] le N b)
    (hs : Γ ⊢[PRAAx] lt s (pw b N)) (inc : Γ ⊢[PRAAx] increasingRows (digitRows b N s) N)
    (hz : Γ ⊢[PRAAx] displacement (digitRows b N s) N ≐ zero) :
    Γ ⊢[PRAAx] s ≐ firstWord b N := by
  have p := initial_of_zero inc hz
  refine SourceCoefficientReductionRadix.eq_of_digits b N s _ hb hs (first_word_lt N hb) ?_
  ipra_step [hi] with [p,hb,fit]
  exact (digit_rows_at _ _ hi).eqSymm.eqTrans
    ((initial_at _ _ _ p hi).eqTrans (first_digit hb fit hi).eqSymm)

#print axioms initial_of_zero
#print axioms zero_of_initial
#print axioms increasing_of_initial
#print axioms first_word_lt
#print axioms first_digit
#print axioms first_initial
#print axioms first_of_zero

end LeanProofs.IPRA.Analysis.GaussianMinorProjection
