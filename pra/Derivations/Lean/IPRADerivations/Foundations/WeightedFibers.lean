import IPRADerivations.Foundations.NaturalHistogram

/-! # Grouping weighted terms by a bounded map

Each column of the table has its weight in a single row. The map may
have repeated values and empty fibers. The row sums preserve the total. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.NaturalHistogram

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def routed (f g : PTm 2) : PTm 3 :=
  eqb (inst2 g (var 1) (sndT (var 2))) (var 0) * inst2 f (var 1) (fstT (var 2))

theorem routed_at (f g : PTm 2) (i j x y : PTm n) :
    Γ ⊢[PRAAx] inst3 (routed f g) i j (pairT x y) ≐ eqb (inst2 g j y) i * inst2 f j x := by
  ipra_eval! [routed,subst_inst2,subst_eqb]

def fiber (f g : PTm 2) (J x y i : PTm n) :=
  inst2 (oB (routed f g)) i (pairT J (pairT x y))
ipra_subst fiber [subst_inst2]

theorem fiber_sum (f g : PTm 2) (J x y i : PTm n) :
    Γ ⊢[PRAAx] fiber f g J x y i ≐
      ap2 (sumF (rowB (routed f g))) J (pairT i (pairT x y)) :=
  oB_at _ _ _ _

private theorem column_sum (f g : PTm 2) (x y N j : PTm n)
    (fit : Γ ⊢[PRAAx] lt (inst2 g j y) N) :
    Γ ⊢[PRAAx] inst2 (pB (routed f g)) j (pairT N (pairT x y)) ≐ inst2 f j x := by
  refine (pB_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (sum_delta (var 1) (x := inst2 f j x) fit))
  apply sum_congr_bounded
  ipra_enter [_hi] using [subst_inst2]
  exact (Fubini.col_pt _ _ _ _).eqTrans
    ((routed_at _ _ _ _ _ _).eqTrans (delta_at (var 1) _ _ _).eqSymm)

theorem total_fibers (f g : PTm 2) (N J x y : PTm n)
    (fit : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      lt (inst2 g (var 0) (Syn.shift y)) (Syn.shift N))) :
    Γ ⊢[PRAAx] ap2 (sumF (oB (routed f g))) N (pairT J (pairT x y)) ≐
      ap2 (sumF f) J x := by
  refine (fubini _ _ _ _).eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [hi]
  exact column_sum f g _ _ _ _ (fit.allOpen.wk.impE hi)

#print axioms routed_at
#print axioms fiber_sum
#print axioms total_fibers

end LeanProofs.IPRA.Foundations.NaturalHistogram
