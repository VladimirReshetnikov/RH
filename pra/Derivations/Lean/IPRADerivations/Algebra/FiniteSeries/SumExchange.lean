import IPRADerivations.Algebra.FiniteSeries.Extend
import IPRADerivations.Algebra.FiniteSeries.IteratedProducts

/-! Exchange the two sums of a rectangular array of truncated series. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def nestedData (q F N k x : PTm n) := pairT (pairT q F) (pairT N (pairT k x))
omit [Coefficients] in
ipra_subst nestedData

def nestedBody (f : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  jetSum f (fstT a) (sndT a) (fstT b) (fstT (sndT b)) (pairT (var 0) (sndT (sndT b)))

theorem nested_at (f : PTm 2) (q F N k x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (nestedBody f) i (nestedData q F N k x) ≐
      jetSum f q F N k (pairT i x) := by
  ipra_eval [nestedBody,nestedData,subst_jetSum]

/-- Row i contains the terms f(j,(i,x)) for j below k. -/
def nestedSum (f : PTm 2) (q F N m k x : PTm n) :=
  jetSum (nestedBody f) q F N m (nestedData q F N k x)
omit [Coefficients] in
ipra_subst nestedSum [subst_jetSum,subst_nestedData]

theorem nested_sum_empty (f : PTm 2) (q F N m x : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] nestedSum f q F N m zero x ≐ jetZero q F N := by
  refine (jet_sum_extend (nestedBody f) q F N zero m _ hq (zero_le _) ?_).eqTrans
    (jet_sum_zero _ _ _ _ _)
  ipra_enter [_hi,_lo] using [subst_nestedData,subst_jetZero]
  exact (nested_at _ _ _ _ _ _ _).eqTrans (jet_sum_zero _ _ _ _ _)

private theorem add_column (f g : PTm 2) (q F N i k x y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      inst2 f (var 0) (pairT (Syn.shift i) (Syn.shift x)) ≐
      inst2 g (Syn.shift i) (pairT (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] nestedSum g q F N k (succ i) y ≐
      jetAdd q F N (nestedSum g q F N k i y) (jetSum f q F N k (pairT i x)) := by
  refine jet_sum_add (nestedBody g) f (nestedBody g) q F N k
    (nestedData q F N i y) (pairT i x) (nestedData q F N (succ i) y) hq ?_
  ipra_enter [hj] using [subst_nestedData,subst_pairT]
  refine (nested_at _ _ _ _ _ _ _).eqTrans ((jet_sum_succ _ _ _ _ _ _).eqTrans ?_)
  exact jet_add_congr _ _ _ (nested_at _ _ _ _ _ _ _).eqSymm (row.allOpen.wk.impE hj).eqSymm

/-- The two programs need only agree on the rectangle. Either dimension may be zero. -/
theorem nested_sum_exchange (f g : PTm 2) (q F N m k x y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift k)) ⟶
        inst2 f (var 0) (pairT (var 1) (Syn.shift (Syn.shift x))) ≐
        inst2 g (var 1) (pairT (var 0) (Syn.shift (Syn.shift y)))))) :
    Γ ⊢[PRAAx] nestedSum f q F N m k x ≐ nestedSum g q F N k m y := by
  ipra_induct_upto m using [subst_nestedSum]
  · exact (jet_sum_zero _ _ _ _ _).eqTrans (nested_sum_empty _ _ _ _ _ _ hq).eqSymm
  · ipra_step [ih,hi] with [hq] using [subst_nestedSum]
    ipra_scope i sh Δ shifting [q,F,N,k,x,y]
    have row := h.allOpen.wk2.impE hi
    refine (jet_sum_succ _ _ _ _ _ _).eqTrans ?_
    refine (jet_add_congr _ _ _ ih (nested_at _ _ _ _ _ _ _)).eqTrans ?_
    exact (add_column f g q' F' N' i k' x' y' hq row).eqSymm

#print axioms subst_nestedData
#print axioms nested_at
#print axioms subst_nestedSum
#print axioms nested_sum_empty
#print axioms nested_sum_exchange

end LeanProofs.IPRA.Algebra.FiniteSeries
