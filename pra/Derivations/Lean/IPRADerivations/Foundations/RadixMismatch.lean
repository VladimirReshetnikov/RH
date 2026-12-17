import IPRADerivations.Foundations.RadixUniqueness

/-!
# A differing digit for two distinct bounded words

Bounded search reads the least significant position first. The bound
itself excludes the degenerate bases zero and one for distinct words.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.RadixMismatch

open_ipra
open RuntimePermutationWords (digit subst_digit)
open BoundedReflection (allB all_cases all_elim all_fail eqb_cases one_ne_zero)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionRadix (eq_of_digits)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def equalDigit : PTm 2 :=
  eqb (digit (fstT (var 1)) (fstT (sndT (var 1))) (var 0))
    (digit (fstT (var 1)) (sndT (sndT (var 1))) (var 0))

private theorem equal_digit_at (B x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 equalDigit i (pairT B (pairT x y)) ≐ eqb (digit B x i) (digit B y i) := by
  have tail := snd_pair (Γ := Γ) B (pairT x y)
  ipra_congr (eqb (digit (var 0) (var 1) (var 3)) (digit (var 0) (var 2) (var 3)) : PTm 4)
    with [fst_pair B (pairT x y), tail.fstE, tail.sndE, .eqRefl i]
    using [equalDigit,inst2,subst_digit,subst_eqb]

def firstDifference (B L x y : PTm n) : PTm n :=
  Search.mu equalDigit L (pairT B (pairT x y))

ipra_subst firstDifference [Search.mu,subst_ap2,subst_pairT]

private theorem digit_eq {B L x y i : PTm n}
    (h : Γ ⊢[PRAAx] allB equalDigit L (pairT B (pairT x y)) ≐ one)
    (hi : Γ ⊢[PRAAx] lt i L) : Γ ⊢[PRAAx] digit B x i ≐ digit B y i := by
  refine .orE (eqb_cases _ _) ?_ (Common.eq_of_eqb Prf.hyp0)
  exact .botE _ ((all_elim equalDigit h hi).wk.impE ((equal_digit_at _ _ _ _).eqTrans Prf.hyp0))

private theorem base_positive {B L x y : PTm n}
    (hx : Γ ⊢[PRAAx] lt x (pw B L)) (hy : Γ ⊢[PRAAx] lt y (pw B L))
    (hne : Γ ⊢[PRAAx] neg (x ≐ y)) : Γ ⊢[PRAAx] lt zero B := by
  refine .orE (lt_or_le zero B) Prf.hyp0 ?_
  have small : le B zero :: Γ ⊢[PRAAx] le (pw B L) one :=
    le_congr (.eqRefl _) (pw_base_one L) (pw_le_pw L (le_trans Prf.hyp0 (zero_le _)))
  have h₁ := Order.le_of_lt_succ (lt_of_lt_of_le hx.wk small)
  have h₂ := Order.le_of_lt_succ (lt_of_lt_of_le hy.wk small)
  exact .botE _ (hne.wk.impE (le_antisymm (le_trans h₁ (zero_le _)) (le_trans h₂ (zero_le _))))

theorem first_difference {B L x y : PTm n}
    (hx : Γ ⊢[PRAAx] lt x (pw B L)) (hy : Γ ⊢[PRAAx] lt y (pw B L))
    (hne : Γ ⊢[PRAAx] neg (x ≐ y)) :
    let i := firstDifference B L x y
    Γ ⊢[PRAAx] (lt i L) ⋏ neg (digit B x i ≐ digit B y i) := by
  have no : Γ ⊢[PRAAx] allB equalDigit L (pairT B (pairT x y)) ≐ zero := by
    refine .orE (all_cases _ _ _) Prf.hyp0 ?_
    ipra_branch yes with [hx, hy, hne]
    refine .botE _ (hne.impE (eq_of_digits B L x y (base_positive hx hy hne) hx hy ?_))
    ipra_step [hi] with [yes] using [allB,subst_pairT,subst_ap2]
    exact digit_eq yes hi
  have fail := all_fail equalDigit no
  refine .andI fail.andE₁ (.impI ?_)
  exact one_ne_zero _ ((eqb_of_eq Prf.hyp0).eqSymm.eqTrans
    ((equal_digit_at _ _ _ _).eqSymm.eqTrans fail.andE₂.wk))

#print axioms first_difference

end LeanProofs.IPRA.Foundations.RadixMismatch
