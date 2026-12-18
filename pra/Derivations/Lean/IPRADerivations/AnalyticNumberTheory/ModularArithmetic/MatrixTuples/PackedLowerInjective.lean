import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLowerPeel

/-! # Independence of the coefficient words for a split list

The induction tests one fixed digit at a time, so the invariant is
quantifier free. The same left inverses as in the lift count suffice. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (word_ext)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d t k j w z B a b y : PTm n}
variable {U S R : PTm 2}

theorem lower_digit_step (hp : Γ ⊢[PRAAx] le two p) (hc : Γ ⊢[PRAAx] rowChart S p d B z)
    (h : Γ ⊢[PRAAx] splitMaps U R p d t k w y)
    (hj : Γ ⊢[PRAAx] lt j k) (l : PTm n)
    (ih : Γ ⊢[PRAAx] (lower U S p zero d t j a w z ≐ lower U S p zero d t j b w z) ⟶
      lt l j ⟶ column p d a l ≐ column p d b l) :
    Γ ⊢[PRAAx] (lower U S p zero d t (succ j) a w z ≐ lower U S p zero d t (succ j) b w z) ⟶
      lt l (succ j) ⟶ column p d a l ≐ column p d b l := by
  ipra_enter [eq,hl] with [hp,hc,h,hj,ih]
  have e := peel_lower hp hc (splitMaps_at h hj) eq
  ipra_cases (Order.lt_succ_cases hl) as [early,last] with [ih,e]
  · exact (ih.impE e.andE₂).impE early
  ipra_rw [last] using [subst_column]
  exact e.andE₁

theorem lower_digit (a b l : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] rowChart S p d B z)
    (h : Γ ⊢[PRAAx] splitMaps U R p d t k w y) :
    Γ ⊢[PRAAx] (lower U S p zero d t k a w z ≐ lower U S p zero d t k b w z) ⟶
      lt l k ⟶ column p d a l ≐ column p d b l := by
  ipra_induct_upto k using [subst_lower,subst_column]
  · exact .impI (.impI (.botE _ (lt_irrefl _ _ (lt_of_lt_of_le Prf.hyp0 (zero_le _)))))
  ipra_step [ih,hj] with [hp,hc,h] using [subst_lower,subst_digit,subst_rowChart,subst_splitMaps]
  exact lower_digit_step hp hc h hj _ ih

theorem lower_injective (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] rowChart S p d B z) (h : Γ ⊢[PRAAx] splitMaps U R p d t k w y)
    (ha : Γ ⊢[PRAAx] lt a (size p d k)) (hb : Γ ⊢[PRAAx] lt b (size p d k))
    (e : Γ ⊢[PRAAx] lower U S p zero d t k a w z ≐ lower U S p zero d t k b w z) :
    Γ ⊢[PRAAx] a ≐ b := by
  have same : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      digit (Syn.shift (pw p d)) (Syn.shift a) (var 0) ≐
      digit (Syn.shift (pw p d)) (Syn.shift b) (var 0)) := by
    ipra_enter [hj] with [hp,hc,h,e] using [subst_lower,subst_digit,subst_rowChart,subst_splitMaps]
    exact ((lower_digit _ _ _ hp hc h).impE e).impE hj
  exact word_ext (pw_one_le (le_trans Common.one_le_two hp) _) ha hb (same.allOpen.wk.impE .hyp0)

#print axioms lower_injective

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
