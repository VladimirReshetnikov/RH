import IPRADerivations.Core.Search
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTest

/-! # The length of the initial independent segment of a matrix -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N C k : PTm n}

private def prefixTest : PTm 2 :=
  inst2 keep (sndT (sndT (var 1))) (data (fstT (var 1)) (fstT (sndT (var 1))) (succ (var 0)))

def independentLength (p N C : PTm n) := Search.mu prefixTest N (data p N C)

def maximalPrefix (p N C k : PTm n) :=
  le k N ⋏ independent p N (matrix p N C) zero k ⋏
    (lt k N ⟶ neg (independent p N (matrix p N C) zero (succ k)))

ipra_subst independentLength [Search.mu,subst_data]
ipra_subst maximalPrefix [subst_independent,subst_matrix]

private theorem prefixTest_at (p N C k : PTm n) :
    Γ ⊢[PRAAx] inst2 prefixTest k (data p N C) ≐ inst2 keep C (data p N (succ k)) := by
  ipra_eval [prefixTest,data,subst_inst2]
  exact (keep_at _ _ _ _).eqSymm

theorem independentLength_le (p N C : PTm n) :
    Γ ⊢[PRAAx] le (independentLength p N C) N :=
  (Search.search_spec _ zero _).andE₁

theorem independentLength_before (h : Γ ⊢[PRAAx] lt k (independentLength p N C)) :
    Γ ⊢[PRAAx] independent p N (matrix p N C) zero (succ k) :=
  of_kept (.impI ((Search.search_minimal h).wk.impE ((prefixTest_at _ _ _ _).eqTrans .hyp0)))

theorem independentLength_stop (h : Γ ⊢[PRAAx] lt (independentLength p N C) N) :
    Γ ⊢[PRAAx] neg (independent p N (matrix p N C) zero (succ (independentLength p N C))) := by
  have a := (Search.search_spec (Γ:=Γ) (f:=prefixTest) N zero (data p N C)).andE₂.andE₁.impE h
  exact .impI (one_ne_zero _ (((prefixTest_at _ _ _ _).eqTrans (kept Prf.hyp0)).eqSymm.eqTrans a.wk))

theorem independentLength_spec (p N C : PTm n) :
    Γ ⊢[PRAAx] maximalPrefix p N C (independentLength p N C) := by
  refine .andI (independentLength_le _ _ _) (.andI ?_ (.impI (independentLength_stop .hyp0)))
  ipra_cases (eq_or_ne (independentLength p N C) zero) as [z,ne]
  · ipra_rw [z] using [subst_independent]
    exact empty _ _ _ _
  have r := Common.pos_of_one_le (OrderTactics.one_le_of_ne_zero ne)
  have a := independentLength_before (Common.pred_lt r)
  ipra_rw [r.eqSymm] at a using [subst_independent]
  exact a

#print axioms independentLength_spec

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
