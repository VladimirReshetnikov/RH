import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiJacobiOrderRows
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiOrderTelescope
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiUnitOrders

/-! # Reducing translated floor sums to individual Jacobi order rows

At each nonexceptional step we need the low-bit sums at two opposite
units. It suffices to test reduced representatives even when the requested
translation lies outside the unit interval. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.IntOrder (zabs subst_zabs zabs_congr zabs_neg)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility (dvd_zabs_add)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M m N j c t : PTm n}

def lowZeros (x : ZB) (M m j w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ (gcd (var 0) (Syn.shift M) ≐ one) ⟶
    dvd (Syn.shift m) (zabs (jacobiSum x (var 0) (Syn.shift M) (Syn.shift j) (Syn.shift w))))
ipra_subst lowZeros [↓Gcd.subst_gcd,dvd,rem,subst_ap2,subst_zabs,subst_jacobiSum]

def jacobiZeros (x : ZB) (M m c w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift c) ⟶ neg (dvd (Syn.shift M) (var 0)) ⟶
    neg (dvd (Syn.shift M) (succ (var 0))) ⟶
    lowZeros x (Syn.shift M) (Syn.shift m) (var 0) (Syn.shift w))
ipra_subst jacobiZeros [dvd,rem,subst_ap2,subst_lowZeros]

theorem low_zero (x : ZB) (w : PTm n)
    (ht : Γ ⊢[PRAAx] lt t M) (ut : Γ ⊢[PRAAx] gcd t M ≐ one)
    (h : Γ ⊢[PRAAx] lowZeros x M m j w) :
    Γ ⊢[PRAAx] dvd m (zabs (jacobiSum x t M j w)) := by
  unfold lowZeros at h
  ipra_elim h at t with [ht,ut] using [↓Gcd.subst_gcd,dvd,rem,subst_ap2,↓subst_zabs,subst_jacobiSum]

theorem increment_of_low (x : ZB) (w : PTm n)
    (hm : Γ ⊢[PRAAx] le two M) (hd : Γ ⊢[PRAAx] le one m)
    (ut : Γ ⊢[PRAAx] gcd t M ≐ one) (h : Γ ⊢[PRAAx] lowZeros x M m j w) :
    Γ ⊢[PRAAx] dvd m (zabs (increment x t M j w)) := by
  have ht := Euler.rem_lt hm t
  have u := Euler.cop_rem hm ut
  have r := UnitReflection.reflected hm ht u
  refine dvd_congr (zabs_congr ?_) (dvd_zabs_add (Common.pos_of_one_le hd)
    (low_zero x w r.andE₁ r.andE₂ h) (dvd_congr (zabs_neg _).eqSymm (low_zero x w ht u h)))
  ipra_zlc -increment_difference x j w hm ut

theorem translated_of_jacobi (x : ZB) (w : PTm n)
    (hm : Γ ⊢[PRAAx] le two M) (hd : Γ ⊢[PRAAx] le one m)
    (ut : Γ ⊢[PRAAx] gcd t M ≐ one) (h : Γ ⊢[PRAAx] jacobiZeros x M m c w) :
    Γ ⊢[PRAAx] dvd m (zabs (translatedUnitSum x t M c w)) := by
  refine telescope x w hm hd ut ?_
  unfold jacobiZeros at h
  ipra_enter [hj,a,b] with [hm,hd,ut] using [↓Gcd.subst_gcd,dvd,rem,subst_ap2]
  exact increment_of_low x _ hm hd ut (((h.allOpen.wk.wk.wk.impE hj).impE a).impE b)

theorem units_of_jacobi (x : ZB) (w : PTm n)
    (hn : Γ ⊢[PRAAx] le two N) (hd : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] jacobiZeros x (N*m) m c w) :
    Γ ⊢[PRAAx] unitZeros x N m c w := by
  have hm := le_congr (Common.mul_one_right two) (.eqRefl _) (Common.mul_le_mul hn hd)
  unfold unitZeros
  ipra_enter [_ht,ut] with [hm,hd,h] using [↓Gcd.subst_gcd,subst_jacobiZeros]
  exact translated_of_jacobi x _ hm hd ut h

#print axioms subst_lowZeros
#print axioms subst_jacobiZeros
#print axioms low_zero
#print axioms increment_of_low
#print axioms translated_of_jacobi
#print axioms units_of_jacobi

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
