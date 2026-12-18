import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovTriangle
import IPRADerivations.Foundations.BoundedInductTactic

/-! Evaluation at v, Xv, …, X^L v recovers all the probe
digits of a perturbed covector. The moments above L are
arbitrary and the moment at L may be any unit. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def agrees (b : PTm 2) (x y j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift j) ⟶ inst2 b (var 0) (Syn.shift x) ≐ inst2 b (var 0) (Syn.shift y))

def scan (c b : PTm 2) (p L z x y j : PTm n) :=
  lt (inst2 b j x) p ⋏ lt (inst2 b j y) p ⋏
  rem (probeSum c b L j z x (succ L)) p ≐ rem (probeSum c b L j z y (succ L)) p

def matchesAll (c b : PTm 2) (p L z x y : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift L)) ⟶
    scan c b (Syn.shift p) (Syn.shift L) (Syn.shift z) (Syn.shift x) (Syn.shift y) (var 0))

ipra_subst agrees [Syn.subst_shift,Syn.shift_subst]
ipra_subst scan
ipra_subst matchesAll [Syn.subst_shift,Syn.shift_subst]

theorem before (c b : PTm 2) (L j z x y : PTm n) (h : Γ ⊢[PRAAx] agrees b x y j) :
    Γ ⊢[PRAAx] probeSum c b L j z x j ≐ probeSum c b L j z y j := by
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_args]
  exact (body_at _ _ _ _ _ _ _).eqTrans ((congrMul (.eqRefl _) (h.allOpen.wk.impE hi)).eqTrans
    (body_at _ _ _ _ _ _ _).eqSymm)

theorem advance (c b : PTm 2) (p L z x y j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] gcd (inst2 c L z) p ≐ one)
    (hz : Γ ⊢[PRAAx] vanishes c L z) (hj : Γ ⊢[PRAAx] lt j (succ L))
    (h : Γ ⊢[PRAAx] scan c b p L z x y j)
    (prev : Γ ⊢[PRAAx] agrees b x y j) :
    Γ ⊢[PRAAx] agrees b x y (succ j) := by
  have lastAt := Order.le_of_lt_succ hj
  have eq := h.andE₂.andE₂
  have hxy := digit _ _ _ _ _ _ hp hd h.andE₁ h.andE₂.andE₁ (before c b L j z x y prev)
    ((congrAp2 remF (last c b L j z x lastAt hz).eqSymm (.eqRefl _)).eqTrans
      (eq.eqTrans (congrAp2 remF (last c b L j z y lastAt hz) (.eqRefl _))))
  unfold agrees
  ipra_enter [hi] with [hxy]
  ipra_cases (Order.lt_succ_cases hi) as [early,hit] with [hxy]
  · exact prev.allOpen.wk2.impE early
  · ipra_rw [hit] using [subst_inst2]
    exact hxy

theorem recover (c b : PTm 2) (p L z x y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] gcd (inst2 c L z) p ≐ one)
    (hz : Γ ⊢[PRAAx] vanishes c L z) (h : Γ ⊢[PRAAx] matchesAll c b p L z x y) :
    Γ ⊢[PRAAx] agrees b x y (succ L) := by
  ipra_binduct_upto (succ L) using [subst_agrees]
  · unfold agrees
    ipra_enter [hi]
    exact not_succ_le_self _ _ (le_trans (Order.succ_le_succ (zero_le _)) hi)
  · ipra_step [ih,hj] with [hp,hz] using [subst_agrees,subst_vanishes]
    have unit := Gcd.shift_coprime hd
    simp only [Syn.shift,subst_inst2] at unit
    exact advance _ _ _ _ _ _ _ _ hp unit.wk2 hz hj (h.allOpen.wk2.impE hj) ih

#print axioms recover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
