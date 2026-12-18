import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovFamily

/-! Count a fibre using only moments of an orbit, the left and
right matrix recurrences, and a list of distinct covectors with
the prescribed evaluations. No packing assumptions are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pair_of_members (X : PTm 3) (A v c W : PTm 2) (p N L z B i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (hA : Γ ⊢[PRAAx] reverseRows X A p N L z) (hv : Γ ⊢[PRAAx] columns X v p N L z)
    (hc : Γ ⊢[PRAAx] moments A v c p N L z)
    (h : Γ ⊢[PRAAx] family W v c p N L z B)
    (hi : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j (pw p (succ L)*B)) :
    Γ ⊢[PRAAx] pairTest (repeated W) A v c p N L z i j := by
  have hd := Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two hp) (succ L))
  have fi := Division.quo_lt_of_lt_mul hd (lt_of_lt_of_le hi (le_of_lt hj))
  have fj := Division.quo_lt_of_lt_mul hd hj
  ipra_rcases member W v c _ _ _ _ _ _ h fi as ⟨x,uniq⟩
  have y := (member W v c _ _ _ _ _ _ h fj).andE₁
  refine .andI ?_ ?_
  · unfold shared
    ipra_enter [ht] with [hp,hA,hv,hc,x,y] using [subst_reverseRows,subst_columns,subst_moments,
      subst_observed,subst_dot,subst_input]
    have fit := Order.le_of_lt_succ ht
    exact .andI (read X _ _ _ _ _ _ _ _ hp fit hA hv hc)
      ((repeated_value _ _ _ _ _ _ _ _ _ x fit).eqTrans
        (repeated_value _ _ _ _ _ _ _ _ _ y fit).eqSymm)
  · have u : Γ ⊢[PRAAx] equalMod W p N (pairT (quo i (pw p (succ L))) z)
        (pairT (quo j (pw p (succ L))) z) ⟶ quo i (pw p (succ L)) ≐ quo j (pw p (succ L)) := by
      ipra_elim uniq at (quo j (pw p (succ L))) with [fj] using [uniqueAt, subst_equalMod]
    exact .impI (u.wk.impE (repeated_eq _ _ _ _ _ _ _ .hyp0))

theorem count_list (X : PTm 3) (A v c W : PTm 2) (p L k z B : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] gcd (inst2 c L z) p ≐ one)
    (hz : Γ ⊢[PRAAx] vanishes c L z)
    (hA : Γ ⊢[PRAAx] reverseRows X A p (succ L+k) L z)
    (hv : Γ ⊢[PRAAx] columns X v p (succ L+k) L z)
    (hc : Γ ⊢[PRAAx] moments A v c p (succ L+k) L z)
    (h : Γ ⊢[PRAAx] family W v c p (succ L+k) L z B) :
    Γ ⊢[PRAAx] le B (pw p k) := by
  refine count (repeated W) A v c _ _ _ _ _ hp hd hz ?_
  unfold admissible atFirst
  ipra_enter [hj,hi] with [hp,hA,hv,hc,h] using [subst_reverseRows,subst_columns,subst_moments,
    subst_family,subst_pairTest]
  exact pair_of_members X _ _ _ _ _ _ _ _ _ _ _ hp hA hv hc h hi hj

#print axioms count_list

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
