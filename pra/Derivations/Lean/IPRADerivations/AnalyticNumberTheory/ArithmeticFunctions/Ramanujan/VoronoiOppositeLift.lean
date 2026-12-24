import IPRADerivations.Algebra.IntegerPowerTaylor
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiFilter
import IPRADerivations.Core.RewriteTactics

/-! # Opposite lifts in the filtered floor difference

The lifts at j and m−1−j add to Nm, so deletion modulo a divisor of
m treats them alike. Expanding the first power about the negative of
the second gives the signed difference and an integral error. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.Algebra.IntegerPowerTaylor (tail subst_tail tail_zero reflected_of_sum)
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign subst_sign sign_zero)
open LiftedResidue (carry subst_carry)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m a p j : PTm n}

def keepBit (p t : PTm n) := monus one (eqb (rem t p) zero)
ipra_subst keepBit [rem,subst_ap2]

private theorem opposite_bit {t x : PTm n} (h : Γ ⊢[PRAAx] dvd p (t+x)) :
    Γ ⊢[PRAAx] keepBit p t ≐ keepBit p x := by
  ipra_cases (eq_or_ne (rem t p) zero) as [hit,miss] with [h]
  · have hx := dvd_sub_all (dvd_congr (add_comm t x) h) hit
    exact congrMonus (.eqRefl one) ((eqb_of_eq hit).eqTrans (eqb_of_eq hx).eqSymm)
  · have hx : _ ⊢[PRAAx] neg (dvd p x) := .impI (miss.wk.impE (dvd_sub_all h.wk Prf.hyp0))
    exact congrMonus (.eqRefl one) ((eqb_of_ne miss).eqTrans (eqb_of_ne hx).eqSymm)

def powerError (x t u e : PTm n) :=
  sign (pred e) * ZT.ofNat (e * pw x (pred e)) + ZT.ofNat u * tail x t (pred e)
ipra_subst powerError [subst_sign,subst_tail,pw,subst_ap2]

private theorem opposite_power (e : PTm n) {x t u : PTm n} (h : Γ ⊢[PRAAx] x+t ≐ u) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (pw t e))
      (sign e * ZT.ofNat (pw x e) + ZT.ofNat u * powerError x t u e) := by
  have base : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (pw t zero))
      (sign zero * ZT.ofNat (pw x zero) + ZT.ofNat u * powerError x t u zero) := by
    have hz : Γ ⊢[PRAAx] ZT.eq (tail x t (pred zero)) (ZT.ofNat zero) := by
      ipra_rw [pred_zero] using [subst_tail]
      exact tail_zero _ _
    ipra_lc [powerError] natEq (pw_zero (Γ := Γ) t) - 𝔞 (pw x zero) * ZT.toZ_eq (sign_zero (Γ := Γ)) -
      natEq (pw_zero (Γ := Γ) x) - 𝔞 (u*u) * ZT.toZ_eq hz
  ipra_cases (zero_or_succ e) as [hz,hs] with [h,base]
  · ipra_rw [hz] using [subst_powerError,subst_sign,pw,subst_ap2]
    exact base
  · ipra_rw [hs] using [subst_powerError,subst_sign,pw,subst_ap2]
    unfold powerError
    ipra_rw [pred_succ (pred e)] using [subst_sign,subst_tail,pw,subst_ap2]
    change _ ⊢[PRAAx] ZT.eq (ZT.ofNat (pw t (succ (pred e))))
      (sign (succ (pred e)) * ZT.ofNat (pw x (succ (pred e))) + ZT.ofNat u *
        (sign (pred e) * ZT.ofNat (succ (pred e) * pw x (pred e)) + ZT.ofNat u * tail x t (pred e)))
    ipra_zlc reflected_of_sum (pred e) h

/-- Both floor quotients have the same weight and the same deletion test. -/
def floorDiffTerm (N m c e a p j : PTm n) :=
  let t := a+j*N
  ZT.ofNat (keepBit p t * pw t e) *
    (ZT.ofNat (carry N m c a j) - ZT.ofNat (quo (monus (N*m) t * c) (N*m)))
ipra_subst floorDiffTerm [ZT.subst_sub,subst_keepBit,subst_carry,pw,quo,subst_ap2]

def floorDiffError (N m c e a p j : PTm n) :=
  let t := a+j*N
  let j' := monus m (succ j)
  let b := monus N a
  (-(ZT.ofNat (N * keepBit p t * carry N m c b j') * powerError (b+j'*N) t (N*m) e))
ipra_subst floorDiffError [ZT.subst_neg,subst_keepBit,subst_carry,subst_powerError]

private theorem assemble (q : PTm n) {b b' Q q' f g : PTm n} {s E : ZT n}
    (hb : Γ ⊢[PRAAx] b ≐ b') (hq : Γ ⊢[PRAAx] Q ≐ q')
    (hp : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat f) (s * ZT.ofNat g + ZT.ofNat (N*m) * E)) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (b*f) * (ZT.ofNat q - ZT.ofNat Q))
      (ZT.ofNat (b*(q*f)) - s * ZT.ofNat (b'*(q'*g)) +
        ZT.ofNat m * (-(ZT.ofNat (N*b*q') * E))) := by
  ipra_lc -𝔞 (b*q') * ZT.toZ_eq hp - 𝔞 (b*f) * natEq hq - ZT.toZ Γ s * 𝔞 (g*q') * natEq hb

theorem floor_diff_term (c e : PTm n) (ha : Γ ⊢[PRAAx] le a N)
    (hj : Γ ⊢[PRAAx] lt j m) (div : Γ ⊢[PRAAx] dvd p m) :
    Γ ⊢[PRAAx] ZT.eq (floorDiffTerm N m c e a p j)
      (ZT.ofNat (filtered N m c e a p j) -
        sign e * ZT.ofNat (filtered N m c e (monus N a) p (monus m (succ j))) +
        ZT.ofNat m * floorDiffError N m c e a p j) := by
  let t := a+j*N
  let x := monus N a + monus m (succ j)*N
  have sum : Γ ⊢[PRAAx] t+x ≐ N*m := by
    ipra_lc [t,x] -natEq (eq_add_of_le ha) - 𝔞 N * natEq (eq_add_of_le hj)
  have bit := opposite_bit (dvd_congr sum.eqSymm (dvd_congr (mul_comm m N) (dvd_mul_all N div)))
  have hq : Γ ⊢[PRAAx] quo (monus (N*m) t * c) (N*m) ≐
      carry N m c (monus N a) (monus m (succ j)) :=
    congrAp2 quoF (congrMul (Common.monus_of_eq sum.eqSymm) (.eqRefl c)) (.eqRefl _)
  exact assemble (carry N m c a j) bit hq (opposite_power e ((add_comm x t).eqTrans sum))

#print axioms subst_floorDiffTerm
#print axioms subst_floorDiffError
#print axioms floor_diff_term

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
