import IPRADerivations.Algebra.FiniteSeries.TableSums

/-! # Extending finite table sums by zero terms -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_sum_congr (f g : PTm 2) (q F N t x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] jetSum f q F N t x ≐ jetSum g q F N t y := by
  ipra_induct_upto t using [subst_jetSum]
  · exact (jet_sum_zero _ _ _ _ _).eqTrans (jet_sum_zero _ _ _ _ _).eqSymm
  · ipra_step [ih,hi] using [subst_jetSum]
    refine (jet_sum_succ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_sum_succ _ _ _ _ _ _).eqSymm)
    exact jet_add_congr _ _ _ ih (h.allOpen.wk2.impE hi)

/-- A sum has reduced coefficients, so adding the zero table preserves its code. -/
theorem jet_add_zero_sum (f : PTm 2) (q F N t x : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetAdd q F N (jetSum f q F N t x) (jetZero q F N) ≐ jetSum f q F N t x := by
  refine (jet_add_comm _ _ _ _ _).eqTrans ?_
  apply sequence_congr_bounded jetAddBody (jetSumBody f)
  ipra_enter [hi] with [hq] using [subst_jetAddData,subst_jetZero,subst_jetSum,subst_jetSumData]
  refine (jet_add_body _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_sum_body _ _ _ _ _ _).eqSymm)
  exact (sum_congr _ _ (jet_zero_at _ _ _ _ hi) (jet_sum_at _ _ _ _ _ _ _ hi)).eqTrans
    (empty_add_fold _ _ _ _ _ hq)

/-- Truncating at m preserves a sum if all terms from m through t−1 vanish. -/
theorem jet_sum_extend (f : PTm 2) (q F N m t x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le m t)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶ le (Syn.shift m) (var 0) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ jetZero (Syn.shift q) (Syn.shift F) (Syn.shift N))) :
    Γ ⊢[PRAAx] jetSum f q F N t x ≐ jetSum f q F N m x := by
  refine Prf.impE (φ := le m t) ?_ hm
  ipra_induct_upto t using [subst_jetSum]
  · ipra_enter [hl]
    ipra_rw [le_antisymm hl (zero_le _)] using [subst_jetSum]
  · ipra_step [ih,hi] with [hq] using [subst_jetSum]
    have tail := h.allOpen.wk2.impE hi
    ipra_enter [hl] with [hq,ih,tail]
    ipra_cases (lt_or_eq_of_le hl) as [ltm,e] with [hq,ih,tail]
    · have live := Common.le_of_lt_succ ltm
      refine (jet_sum_succ _ _ _ _ _ _).eqTrans ?_
      exact (jet_add_congr _ _ _ (ih.impE live) (tail.impE live)).eqTrans
        (jet_add_zero_sum _ _ _ _ _ _ hq)
    · ipra_rw [e] using [subst_jetSum]

#print axioms jet_sum_congr
#print axioms jet_add_zero_sum
#print axioms jet_sum_extend

end LeanProofs.IPRA.Algebra.FiniteSeries
