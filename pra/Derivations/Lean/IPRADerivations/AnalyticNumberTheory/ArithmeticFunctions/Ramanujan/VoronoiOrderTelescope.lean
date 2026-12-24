import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiExceptionalOrders
import IPRADerivations.DiophantineNumberTheory.Divisibility.Signed
import IPRADerivations.Foundations.BoundedInductTactic

/-! # From consecutive nonexceptional differences to a floor sum

The bound c may cross the modulus repeatedly. Exceptional differences
are zero, so divisibility only needs to be checked between two
consecutive nonmultiples of M. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.IntOrder (zabs subst_zabs zabs_congr zabs_ofNat)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility (dvd_zabs_add)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M m t j c : PTm n}

private theorem multiple_of_zero (m : PTm n) {a : ZT n}
    (eq : Γ ⊢[PRAAx] ZT.eq a (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] dvd m (zabs a) :=
  dvd_congr ((zabs_congr (ZT.toZ_eq eq)).eqTrans (zabs_ofNat zero)).eqSymm (rem_zero m)

private theorem all_steps (x : ZB) (w : PTm n)
    (hm : Γ ⊢[PRAAx] le two M) (ut : Γ ⊢[PRAAx] gcd t M ≐ one)
    (h : Γ ⊢[PRAAx] neg (dvd M j) ⟶ neg (dvd M (succ j)) ⟶
      dvd m (zabs (increment x t M j w))) :
    Γ ⊢[PRAAx] dvd m (zabs (increment x t M j w)) := by
  ipra_cases (eq_or_ne (rem j M) zero) as [first,a] with [hm,ut,h]
  · exact multiple_of_zero m (increment_zero x w hm ut (.orI₁ first))
  ipra_cases (eq_or_ne (rem (succ j) M) zero) as [last,b] with [hm,ut,h,a]
  · exact multiple_of_zero m (increment_zero x w hm ut (.orI₂ last))
  exact (h.impE a).impE b

theorem telescope (x : ZB) (w : PTm n)
    (hm : Γ ⊢[PRAAx] le two M) (hd : Γ ⊢[PRAAx] le one m)
    (ut : Γ ⊢[PRAAx] gcd t M ≐ one)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift c) ⟶
      neg (dvd (Syn.shift M) (var 0)) ⟶ neg (dvd (Syn.shift M) (succ (var 0))) ⟶
      dvd (Syn.shift m) (zabs (increment x (Syn.shift t) (Syn.shift M) (var 0) (Syn.shift w))))) :
    Γ ⊢[PRAAx] dvd m (zabs (translatedUnitSum x t M c w)) := by
  ipra_induct_upto c using [dvd,rem,subst_ap2,subst_zabs,subst_translatedUnitSum]
  · exact multiple_of_zero m (orders_initial x t M w)
  · ipra_step [ih,hj] with [hm,hd,ut] using
      [↓Gcd.subst_gcd,dvd,rem,subst_ap2,subst_zabs,subst_translatedUnitSum]
    have step := all_steps x _ hm ut (h.allOpen.wk.wk.impE hj)
    exact dvd_congr (zabs_congr (ZT.toZ_eq (orders_step x _ _ hm ut))).eqSymm
      (dvd_zabs_add (Common.pos_of_one_le hd) ih step)

#print axioms telescope

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
