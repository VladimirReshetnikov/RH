import IPRADerivations.Foundations.PrefixShiftAndFrameBudgets

/-! # Diagonal-split and correction valuation budgets

Pure `Foundations/` helpers at arbitrary arity `n` for nonnegative shift
ordering and column-range transitivity in diagonal-correction certificates:
- `zle_zero_ofNat`, `zle_neg_of_zero_le`, `zle_sub_le_of_zero_le`
- `le_trans_three`, `one_le_of_one_le_le`, `zle_nonneg_add` -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.DiagonalSplitAndCorrectionBudgets

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `0 ≤ ofNat k` in `ZT n`. -/
theorem zle_zero_ofNat (k : PTm n) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (ZT.ofNat k) := by
  unfold zle
  exact le_congr (add_zero zero).eqSymm (.eqRefl _) (zero_le _)

/-- `0 ≤ v → -v ≤ 0` in `ZT n`. -/
theorem zle_neg_of_zero_le (v : ZT n)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat zero) v) :
    Γ ⊢[PRAAx] zle (-v) (ZT.ofNat zero) := by
  ipra_zle zsl h

/-- `0 ≤ v → u - v ≤ u` in `ZT n`. -/
theorem zle_sub_le_of_zero_le (u v : ZT n)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat zero) v) :
    Γ ⊢[PRAAx] zle (u - v) u := by
  ipra_zle zsl h

/-- Three-step transitivity `a ≤ b → b ≤ c → c ≤ d → a ≤ d`. -/
theorem le_trans_three (a b c d : PTm n)
    (h1 : Γ ⊢[PRAAx] le a b)
    (h2 : Γ ⊢[PRAAx] le b c)
    (h3 : Γ ⊢[PRAAx] le c d) :
    Γ ⊢[PRAAx] le a d :=
  le_trans (le_trans h1 h2) h3

/-- `1 ≤ a → a ≤ b → 1 ≤ b`. -/
theorem one_le_of_one_le_le (a b : PTm n)
    (h1 : Γ ⊢[PRAAx] le one a)
    (h2 : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le one b :=
  le_trans h1 h2

/-- `0 ≤ u → 0 ≤ v → 0 ≤ u + v` in `ZT n`. -/
theorem zle_nonneg_add (u v : ZT n)
    (hu : Γ ⊢[PRAAx] zle (ZT.ofNat zero) u)
    (hv : Γ ⊢[PRAAx] zle (ZT.ofNat zero) v) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (u + v) := by
  ipra_zle zsl hu + zsl hv

#print axioms zle_zero_ofNat
#print axioms zle_neg_of_zero_le
#print axioms zle_sub_le_of_zero_le
#print axioms le_trans_three
#print axioms one_le_of_one_le_le
#print axioms zle_nonneg_add

end LeanProofs.IPRA.Foundations.DiagonalSplitAndCorrectionBudgets
