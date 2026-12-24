import IPRADerivations.DiophantineNumberTheory.Divisibility.Signed
import IPRADerivations.Foundations.SignedSums
import IPRADerivations.Foundations.BoundedInductTactic
import IPRADerivations.Core.BinderTactics

/-! # Descent for a signed recurrence modulo a power

Induct on the common precision j up to k. If every entry is divisible
by p^j, multiplication by pM gives one more power at every successor
index. The index map only needs to preserve the finite interval. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility

open_ipra
open LeanProofs.IPRA.IntOrder (zabs subst_zabs zabs_congr zabs_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_descent_step {p j k M : PTm n} {u v : ZT n}
    (hp : Γ ⊢[PRAAx] le two p) (hj : Γ ⊢[PRAAx] lt j k)
    (h : Γ ⊢[PRAAx] dvd (pw p k) (zabs (u - ZT.ofNat (p*M) * v)))
    (hv : Γ ⊢[PRAAx] dvd (pw p j) (zabs v)) :
    Γ ⊢[PRAAx] dvd (pw p (succ j)) (zabs u) := by
  have scaled : Γ ⊢[PRAAx] dvd (pw p (succ j)) (zabs (ZT.ofNat (p*M) * v)) :=
    dvd_congr (zabs_scale _ _).eqSymm (dvd_congr_left (pw_succ p j).eqSymm
      (dvd_congr (by ipra_ring) (dvd_mul_all M (dvd_mul_pair hv (dvd_refl p)))))
  have diff := dvd_trans_all (Common.pw_dvd_of_le p hj) h
  refine dvd_congr (zabs_congr ?_)
    (dvd_zabs_add (Common.pos_pw (Common.pos_of_two_le hp) _) diff scaled)
  rw [ZT.toZ_add,ZT.toZ_sub,sub_add_cancel]

private def allPowers (y : ZB) (N x p j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    dvd (pw (Syn.shift p) (Syn.shift j)) (zabs (y.val (var 0) (Syn.shift x))))
ipra_subst allPowers [Syn.subst_shift,Syn.shift_subst,dvd,pw,subst_ap2,subst_zabs,ZB.subst_val]

private theorem power_at {y : ZB} {N x p j i : PTm n}
    (h : Γ ⊢[PRAAx] allPowers y N x p j) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] dvd (pw p j) (zabs (y.val i x)) := by
  ipra_elim h at i with [hi] using [allPowers,dvd,pw,subst_ap2,subst_zabs,ZB.subst_val]

private def recurrence (y : ZB) (t : PTm 2) (N x a k M p : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (inst2 t (var 0) (Syn.shift a)) (Syn.shift N)) ⋏
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    dvd (pw (Syn.shift p) (Syn.shift k)) (zabs (y.val (var 0) (Syn.shift x) -
      ZT.ofNat (Syn.shift p * Syn.shift M) * y.val (inst2 t (var 0) (Syn.shift a)) (Syn.shift x))))
ipra_subst recurrence [Syn.subst_shift,Syn.shift_subst,dvd,pw,subst_ap2,subst_zabs,ZT.subst_sub,
  ZT.subst_mul,ZT.subst_ofNat,ZB.subst_val,subst_inst2]

private theorem raise_all {y : ZB} {t : PTm 2} {N x a k M p j : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (recurs : Γ ⊢[PRAAx] recurrence y t N x a k M p)
    (ih : Γ ⊢[PRAAx] allPowers y N x p j) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] allPowers y N x p (succ j) := by
  unfold allPowers
  ipra_enter [hi] with [hp,hj,ih] using [subst_allPowers]
  exact power_descent_step hp hj (recurs.andE₂.allOpen.wk.impE hi)
    (power_at ih (recurs.andE₁.allOpen.wk.impE hi))

theorem power_descent (y : ZB) (t : PTm 2) (N x a k M : PTm n) {p : PTm n}
    (hp : Γ ⊢[PRAAx] le two p)
    (next : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      lt (inst2 t (var 0) (Syn.shift a)) (Syn.shift N)))
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      dvd (pw (Syn.shift p) (Syn.shift k)) (zabs (y.val (var 0) (Syn.shift x) -
        ZT.ofNat (Syn.shift p * Syn.shift M) * y.val (inst2 t (var 0) (Syn.shift a)) (Syn.shift x))))) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      dvd (pw (Syn.shift p) (Syn.shift k)) (zabs (y.val (var 0) (Syn.shift x)))) := by
  have recurs : Γ ⊢[PRAAx] recurrence y t N x a k M p := .andI next h
  change Γ ⊢[PRAAx] allPowers y N x p k
  ipra_binduct_upto k using [subst_allPowers]
  · unfold allPowers
    ipra_enter [_hi]
    exact dvd_congr_left (pw_zero _).eqSymm (dvd_of_multiple (one_mul _).eqSymm)
  · ipra_step [ih,hj] with [hp,recurs] using [subst_allPowers,subst_recurrence]
    exact raise_all hp recurs ih hj

#print axioms power_descent_step
#print axioms power_descent

end LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility
