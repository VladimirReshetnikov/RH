import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiUnitSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimeLiftBounds
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitPowerFilter
import IPRADerivations.DiophantineNumberTheory.Divisibility.SignedSum

/-! # Replacing conjugate values by twisted coefficients

Suppose that, on units u at the full level, x(u) agrees modulo
p^k with u^e times y(u mod N). Then each translated summand has
the same residue with either description. No coefficient restriction
is imposed away from the units. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.IntOrder (zabs zabs_congr zabs_ofNat subst_zabs)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility (dvd_signed_mul)
open ModularArithmetic (unit_of_extension keep_of_unit drop_of_nonunit)
open SignedUnitPermutation (unitPart unmask unit_part_off)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m p k u : PTm n}

def twistAgreement (x y : ZB) (N m e w z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (N*m)) ⟶ (gcd (var 0) (Syn.shift (N*m)) ≐ one) ⟶
    dvd (Syn.shift m) (zabs (ZT.ofNat (pw (var 0) (Syn.shift e)) *
      y.val (rem (var 0) (Syn.shift N)) (Syn.shift z) - x.val (var 0) (Syn.shift w))))
ipra_subst twistAgreement [↓Gcd.subst_gcd,dvd,rem,pw,subst_ap2,subst_zabs,ZT.subst_sub,
  ZT.subst_mul,ZT.subst_ofNat,ZB.subst_val]

private theorem on_unit (x y : ZB) (t c e w z : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (level : Γ ⊢[PRAAx] dvd p m) (hu : Γ ⊢[PRAAx] lt u (N*m))
    (good : Γ ⊢[PRAAx] gcd u (N*m) ≐ one)
    (h : Γ ⊢[PRAAx] twistAgreement x y N m e w z) :
    Γ ⊢[PRAAx] dvd m (zabs ((orderRows (unitPart y)).val u (orderData t N m c e p (pairT N z)) -
      (unitRow x).val u (unitArgs t (N*m) c w))) := by
  have keep : Γ ⊢[PRAAx] keepBit p u ≐ one := keep_of_unit hp level good
  have base := (Gcd.gcd_rem u N).eqTrans (unit_of_extension good)
  have atU : Γ ⊢[PRAAx] dvd m (zabs (ZT.ofNat (pw u e) * y.val (rem u N) z - x.val u w)) := by
    unfold twistAgreement at h
    ipra_elim h at u with [hu,good] using [↓Gcd.subst_gcd,dvd,rem,pw,subst_ap2,↓subst_zabs,
      ZT.subst_sub,ZT.subst_mul,ZT.subst_ofNat,ZB.subst_val]
  let G := floorGap (N*m) c (rem (t*u) (N*m))
  refine dvd_congr (zabs_congr ?_) (dvd_signed_mul m _ G hm atU)
  ipra_lc [G,orderTerm] -ZT.toZ_eq (order_at (Γ := Γ) (unitPart y) t N m c e p (pairT N z) u) +
    ZT.toZ_eq (unit_row_at x t c w good) - 𝔞 (pw u e) * ZT.toZ Γ G *
      (𝔞 (keepBit p u) * ZT.toZ_eq (unmask y z base) + ZT.toZ Γ (y.val (rem u N) z) * natEq keep)

private theorem off_unit (y : ZB) (t c e z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (off : Γ ⊢[PRAAx] neg (gcd u (N*pw p k) ≐ one)) :
    Γ ⊢[PRAAx] ZT.eq (orderTerm (unitPart y) t N (pw p k) c e p (pairT N z) u)
      (ZT.ofNat zero) := by
  let G := floorGap (N*pw p k) c (rem (t*u) (N*pw p k))
  ipra_cases (eq_or_ne (gcd (rem u N) N) one) as [base,miss] with [hp,off]
  · have gone : _ ⊢[PRAAx] keepBit p u ≐ zero := drop_of_nonunit hp off base
    ipra_lc [orderTerm,G] 𝔞 (pw u e) * ZT.toZ _ G *
      ZT.toZ _ ((unitPart y).val (rem u N) (pairT N z)) * natEq gone
  · ipra_zlc [orderTerm,G] 𝔞 (keepBit p u * pw u e) * ZT.toZ _ G * unit_part_off y z miss

theorem order_unit_congr (x y : ZB) (t c e w z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (level : Γ ⊢[PRAAx] dvd p (pw p k))
    (hu : Γ ⊢[PRAAx] lt u (N*pw p k))
    (h : Γ ⊢[PRAAx] twistAgreement x y N (pw p k) e w z) :
    let m := pw p k
    Γ ⊢[PRAAx] dvd m (zabs ((orderRows (unitPart y)).val u (orderData t N m c e p (pairT N z)) -
      (unitRow x).val u (unitArgs t (N*m) c w))) := by
  intro m
  ipra_cases (eq_or_ne (gcd u (N*m)) one) as [good,off] with [hp,level,hu,h]
  · exact on_unit x y t c e w z hp.andE₁ (pw_one_le (le_trans Common.one_le_two hp.andE₁) k)
      level hu good h
  · refine dvd_congr (Prf.eqTrans (zabs_ofNat zero).eqSymm (zabs_congr ?_)) (rem_zero m)
    ipra_lc -ZT.toZ_eq (order_at (unitPart y) t N m c e p (pairT N z) u) -
      ZT.toZ_eq (off_unit y t c e z hp off) + ZT.toZ_eq (unit_row_off x t c w off)

#print axioms subst_twistAgreement
#print axioms order_unit_congr

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
