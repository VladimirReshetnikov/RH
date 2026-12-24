import IPRADerivations.Combinatorics.BinomialLinear

/-! # Integral Taylor expansion of a power about a negative integer

Write z = −x + u. For the power z^(k+1), the constant and linear
terms are (−x)^(k+1) and (k+1)u(−x)^k. The remaining multiple
of u² has an explicit signed quotient, including at u = 0. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Algebra.IntegerPowerTaylor

open_ipra
open LeanProofs.IPRA.Combinatorics.BellPascalInversion (ev od)
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign subst_sign sign_zero sign_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def alternating (x k : PTm n) := sign k * ZT.ofNat (pw x k)
ipra_subst alternating [subst_sign,pw,subst_ap2]

theorem alternating_zero (x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (alternating x zero) (ZT.ofNat one) := by
  ipra_lc [alternating] 𝔞 (pw x zero) * ZT.toZ_eq (sign_zero (Γ := Γ)) + natEq (pw_zero (Γ := Γ) x)

theorem alternating_succ (x k : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (alternating x (succ k)) (-(ZT.ofNat x * alternating x k)) := by
  ipra_lc [alternating] 𝔞 (pw x (succ k)) * ZT.toZ_eq (sign_succ (Γ := Γ) k) -
    ZT.toZ Γ (sign k) * natEq (pw_succ (Γ := Γ) x k)

/-- Multiply the previous remainder by z and add (k+1)(−x)^k. -/
def step : PTm 3 :=
  let k : PTm 3 := var 0
  let x : PTm 3 := fstT (var 2)
  let z : PTm 3 := sndT (var 2)
  let t := succ k * pw x k
  pairT (z * fstT (var 1) + ev k * t) (z * sndT (var 1) + od k * t)

def state (x z k : PTm n) := ap2 (rec2 (pairT zero zero) step) k (pairT x z)
ipra_subst state [subst_ap2,subst_pairT]

def tail (x z k : PTm n) : ZT n := ⟨fstT (state x z k), sndT (state x z k)⟩
ipra_subst tail [ZT.subst,subst_fstT,subst_sndT,subst_state]

theorem tail_zero (x z : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (tail x z zero) (ZT.ofNat zero) := by
  have h : Γ ⊢[PRAAx] state x z zero ≐ pairT zero zero := by ipra_rec2
  ipra_lc [tail] natEq ((congrFst h).eqTrans (fst_pair _ _)) -
    natEq ((congrSnd h).eqTrans (snd_pair _ _))

theorem tail_succ (x z k : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (tail x z (succ k))
      (ZT.ofNat z * tail x z k + ZT.ofNat (succ k) * alternating x k) := by
  have h : Γ ⊢[PRAAx] state x z (succ k) ≐
      pairT (z * fstT (state x z k) + ev k * (succ k * pw x k))
        (z * sndT (state x z k) + od k * (succ k * pw x k)) := by
    ipra_rec2 [step,ev,od,par,pw]
  ipra_lc [tail,alternating,sign] natEq ((congrFst h).eqTrans (fst_pair _ _)) -
    natEq ((congrSnd h).eqTrans (snd_pair _ _))

def terms (x z u k : PTm n) :=
  alternating x (succ k) + ZT.ofNat (succ k * u) * alternating x k +
    ZT.ofNat (u*u) * tail x z k

ipra_subst terms [subst_alternating,subst_tail]

private theorem advance (x z k : PTm n)
    (ih : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (pw z (succ k))) (terms x z (x+z) k)) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (pw z (succ (succ k)))) (terms x z (x+z) (succ k)) := by
  ipra_lc [terms] natEq (pw_succ (Γ := Γ) z (succ k)) + 𝔞 z * ZT.toZ_eq ih -
    ZT.toZ_eq (alternating_succ (Γ := Γ) x (succ k)) -
    𝔞 (succ k * (x+z)) * ZT.toZ_eq (alternating_succ (Γ := Γ) x k) -
    𝔞 ((x+z)*(x+z)) * ZT.toZ_eq (tail_succ (Γ := Γ) x z k)

/-- Taylor expansion to first order with step x+z from −x to z. -/
theorem reflected_power (x z k : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (pw z (succ k))) (terms x z (x+z) k) := by
  ipra_induct k (by trivial) using [subst_terms,pw,subst_ap2]
  · ipra_lc [terms] natEq (pw_one (Γ := Γ) z) - ZT.toZ_eq (alternating_succ (Γ := Γ) x zero) -
      𝔞 z * ZT.toZ_eq (alternating_zero (Γ := Γ) x) -
      𝔞 ((x+z)*(x+z)) * ZT.toZ_eq (tail_zero (Γ := Γ) x z)
  · ipra_step [ih] using [subst_terms,pw,subst_ap2]
    exact advance _ _ _ ih

theorem reflected_of_sum (k : PTm n) {x z u : PTm n} (h : Γ ⊢[PRAAx] x+z ≐ u) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (pw z (succ k)))
      (sign (succ k) * ZT.ofNat (pw x (succ k)) +
        sign k * ZT.ofNat (succ k * u * pw x k) + ZT.ofNat (u*u) * tail x z k) := by
  ipra_lc [terms,alternating] ZT.toZ_eq (reflected_power (Γ := Γ) x z k) +
    (𝔞 (succ k * pw x k) * ZT.toZ Γ (sign k) + 𝔞 (x+z+u) * ZT.toZ Γ (tail x z k)) * natEq h

#print axioms alternating_zero
#print axioms alternating_succ
#print axioms tail_zero
#print axioms tail_succ
#print axioms reflected_power
#print axioms reflected_of_sum

end LeanProofs.IPRA.Algebra.IntegerPowerTaylor
