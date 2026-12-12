import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussComputed

/-! A frequency selector excludes repetitions at smaller conductors.
Setting the panel scale to zero on an excluded channel gives exactly
zero debit, without sampling or estimating an inverse there. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.System

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadNeighborTable (panel bias bias_at)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def chosenScale (A : System) (K E : PTm 1) :=
  eqb E one*pointScale K A.f (num 11) A.d A.q

def chosen (A : System) (K E : PTm 1) := A.sampled K (A.chosenScale K E)

theorem chosen_at (A : System) (K E : PTm 1) (x : PTm n) :
    inst1 (A.chosenScale K E) x = eqb (inst1 E x) one*
      pointScale (inst1 K x) (inst1 A.f x) (num 11) (inst1 A.d x) (inst1 A.q x) := by
  simp only [chosenScale,inst1,PTm.subst_mul,subst_eqb,subst_pointScale,PTm.subst_num,
    one,PTm.subst_succ,PTm.subst_zero]

theorem omitted (A : System) (K E : PTm 1) (N x : PTm n)
    (miss : Γ ⊢[PRAAx] neg (inst1 E x ≐ one)) :
    Γ ⊢[PRAAx] loss (A.chosen K E).Z N x ≐ zero := by
  let W := A.chosenScale K E
  have w : Γ ⊢[PRAAx] inst1 W x ≐ zero := by
    rw [chosen_at]
    exact (congrMul (eqb_of_ne miss) (.eqRefl _)).eqTrans (zero_mul _)
  have e : Γ ⊢[PRAAx] ap2 (sumF (A.read (bias W))) N x ≐ zero := by
    apply sum_zero_of_bounded
    ipra_enter [_hi] with [w] using [subst_inst1]
    rw [read_at,bias_at]
    exact (congrMul (.eqRefl _) w).eqTrans (mul_zero _)
  exact (congrMonus e (.eqRefl _)).eqTrans (zero_monus _)

def rank (A : System) (E : PTm 1) (U : PTm 2) (r : PTm 1) (x : PTm n) :=
  (inst1 E x ≐ one) ⟶ le (inst1 r x+(two*inst1 A.f x+num 7)) (inst1 A.d x) ⋏
    A.separates U (pw (inst1 A.q x) (inst1 r x)) x

ipra_subst rank [subst_separates]

theorem chosen_test (A : System) (K E : PTm 1) (U : PTm 2) (r : PTm 1) (x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x)) (cut : Γ ⊢[PRAAx] le (inst1 A.q x) (succ (inst1 K x)))
    (h : Γ ⊢[PRAAx] A.rank E U r x) :
    Γ ⊢[PRAAx] (A.chosen K E).tests (pw (inst1 A.q x) (inst1 A.f x+num 3))
      (common (inst1 K x) (inst1 A.f x) (num 11) (inst1 A.d x)) x := by
  ipra_rcases eq_or_ne (inst1 E x) one as hit | miss with [hq,cut,h]
  · have t := h.impE hit
    refine A.sampled_test K _ U _ _ hq cut t.andE₁ t.andE₂ ?_
    rw [chosen_at]
    exact (congrMul (eqb_of_eq hit) (.eqRefl _)).eqTrans (one_mul _)
  · exact .orI₁ (A.omitted _ _ _ _ miss)

#print axioms chosen_test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.System
