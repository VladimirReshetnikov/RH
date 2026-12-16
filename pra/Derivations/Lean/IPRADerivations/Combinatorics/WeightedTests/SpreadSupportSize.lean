import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueKernel
import IPRADerivations.Foundations.RuntimePermutationWords
import IPRADerivations.Core.Search
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

/-! # Counting occupied positions in a packed word

A bounded search finds the first vacant position unless the support
is full. Filling exactly one vacancy increases the count by one. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationWords
  (digit subst_digit digitBody digit_body_at data subst_data)
open LeanProofs.IPRA.Search (mu search_minimal search_spec)
open LeanProofs.IPRA.Signum (sg sg_zero)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueKernel (spike spike_at spike_sum)

variable {k : ℕ} {Γ : List (Fm PTm k)}

def occupied : PTm 2 := sg digitBody

def size (q n x : PTm k) := ap2 (sumF occupied) n (data q x)

def firstVacant (q n x : PTm k) := mu digitBody n (data q x)

ipra_subst size
ipra_subst firstVacant [mu]

theorem inst2_occupied (i u : PTm k) : inst2 occupied i u = sg (inst2 digitBody i u) := by
  simp [occupied,inst2,sg]

theorem occupied_at (q x i : PTm k) :
    Γ ⊢[PRAAx] inst2 occupied i (data q x) ≐ sg (digit q x i) := by
  rw [inst2_occupied]
  exact Common.congrSg (digit_body_at _ _ _)

theorem size_le (q n x : PTm k) : Γ ⊢[PRAAx] le (size q n x) n := by
  unfold size
  ipra_sum_lin on n [_hi] using [subst_data]
  rw [inst2_occupied]
  exact Common.sg_le_one _

variable {q n x y j : PTm k}

theorem full (h : Γ ⊢[PRAAx] le n (firstVacant q n x)) : Γ ⊢[PRAAx] le n (size q n x) := by
  unfold size
  apply le_sum_of_one_le
  ipra_enter [hi] with [h] using [subst_data,subst_firstVacant]
  unfold firstVacant at h
  have nz := search_minimal (lt_of_lt_of_le hi h)
  have e := Common.sg_of_one_le (OrderTactics.one_le_of_ne_zero nz)
  rw [inst2_occupied]
  exact le_congr (.eqRefl _) e.eqSymm (le_refl one)

theorem vacant (h : Γ ⊢[PRAAx] lt (size q n x) n) :
    Γ ⊢[PRAAx] lt (firstVacant q n x) n ⋏ digit q x (firstVacant q n x) ≐ zero := by
  have hj : Γ ⊢[PRAAx] lt (firstVacant q n x) n := by
    refine .orE (lt_or_le _ _) .hyp0 (.botE _ ?_)
    exact lt_irrefl _ _ (lt_of_lt_of_le h.wk (full .hyp0))
  exact .andI hj ((digit_body_at _ _ _).eqSymm.eqTrans
    ((search_spec (f := digitBody) n zero (data q x)).andE₂.andE₁.impE hj))

private theorem change_at {i : PTm k}
    (hz : Γ ⊢[PRAAx] digit q x j ≐ zero) (hp : Γ ⊢[PRAAx] le one (digit q y j))
    (same : Γ ⊢[PRAAx] neg (i ≐ j) ⟶ digit q y i ≐ digit q x i) :
    Γ ⊢[PRAAx] sg (digit q x i) + eqb j i ≐ sg (digit q y i) := by
  ipra_rcases eq_or_ne i j as e | e with [hz,hp,same]
  · ipra_rw [eqb_of_eq e.eqSymm,e] using [subst_digit]
    exact (congrAdd ((Common.congrSg hz).eqTrans sg_zero) (.eqRefl _)).eqTrans
      ((zero_add _).eqTrans (Common.sg_of_one_le hp).eqSymm)
  have ne : neg (i ≐ j) :: Γ ⊢[PRAAx] neg (j ≐ i) := .impI (e.wk.impE Prf.hyp0.eqSymm)
  exact (congrAdd (.eqRefl _) (eqb_of_ne ne)).eqTrans
    ((add_zero _).eqTrans (Common.congrSg (same.impE e)).eqSymm)

theorem strict_growth (hj : Γ ⊢[PRAAx] lt j n)
    (hz : Γ ⊢[PRAAx] digit q x j ≐ zero) (hp : Γ ⊢[PRAAx] le one (digit q y j))
    (same : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift n) ⟶ neg (var 0 ≐ Syn.shift j) ⟶
      digit (Syn.shift q) (Syn.shift y) (var 0) ≐ digit (Syn.shift q) (Syn.shift x) (var 0))) :
    Γ ⊢[PRAAx] lt (size q n x) (size q n y) := by
  refine le_congr (.eqRefl _) ?_ (le_refl (succ (size q n x)))
  refine (succ_eq_add_one _).eqTrans ((congrAdd (.eqRefl _) (spike_sum j n hj).eqSymm).eqTrans ?_)
  unfold size
  ipra_sum_lin on n [hi] with [hz,hp] using [subst_data,subst_digit]
  rw [spike_at]
  refine (congrAdd (occupied_at _ _ _) (.eqRefl _)).eqTrans ?_
  exact (change_at hz hp (same.allOpen.wk.impE hi)).eqTrans (occupied_at _ _ _).eqSymm

#print axioms size_le
#print axioms vacant
#print axioms strict_growth

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
