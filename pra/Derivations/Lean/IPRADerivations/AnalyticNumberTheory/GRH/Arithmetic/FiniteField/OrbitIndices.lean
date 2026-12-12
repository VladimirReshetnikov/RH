import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Frobenius

/-! Every distance to the least orbit representative is
strictly below the order. Equal distances give equal words
in a single orbit by multiplicative cancellation. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports
open LeanProofs.IPRA.Foundations.BoundedReflection (ex_intro ex_elim ex_cases)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H a x y : PTm n}

theorem distance_lt (h : Γ ⊢[PRAAx] valid p d H) (a x : PTm n) :
    Γ ⊢[PRAAx] lt (distance p d H a x) (order p d H a) := by
  have z := visits (Γ := Γ) p d H a x (i := zero) (order_pos p d H a)
  have e := (ex_elim _ (ex_intro visited z (bound h _ _))).andE₂
  ipra_cases (ex_cases reaches (order p d H a) (pairT (args p d H a) (pairT x (least p d H a x))))
    as [bad,ok] with [e]
  · exact .botE _ (e.impE ((visited_at _ _ _ _ _ _).eqTrans bad))
  · exact (ex_elim _ ok).andE₁

theorem recover (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (hy : Γ ⊢[PRAAx] lt y (pw p d))
    (f : Γ ⊢[PRAAx] least p d H a x ≐ least p d H a y)
    (e : Γ ⊢[PRAAx] distance p d H a x ≐ distance p d H a y) : Γ ⊢[PRAAx] x ≐ y := by
  refine cancel h (power_mem h ha (distance p d H a y)) hx hy ?_
  have t := (arrive h a x).eqTrans (f.eqTrans (arrive h a y).eqSymm)
  unfold walk at t
  ipra_rw [e] at t using [subst_mul,subst_power]
  exact (comm h _ _).eqTrans (t.eqTrans (comm h _ _))

theorem lengths_bound (h : Γ ⊢[PRAAx] valid p d H) (a : PTm n) :
    Γ ⊢[PRAAx] Permutation.rangeAll lengths (order p d H a) (args p d H a) := by
  unfold Permutation.rangeAll
  ipra_enter [] with [h] using [subst_valid,subst_order,subst_args]
  exact lt_congr (lengths_at _ _ _ _ _).eqSymm (.eqRefl _) (distance_lt h _ _)

#print axioms distance_lt
#print axioms recover
#print axioms lengths_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
