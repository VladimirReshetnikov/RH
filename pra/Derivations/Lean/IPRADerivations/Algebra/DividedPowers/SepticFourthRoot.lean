import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OddOrderFourthRoot
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OddPower
import IPRADerivations.DiophantineNumberTheory.ResidueCharacter
import IPRADerivations.Algebra.DividedPowers.SepticZeta
import IPRADerivations.Algebra.PolynomialWords.QuadraticIrreducible
import IPRADerivations.Foundations.NumeralPrimes
import IPRADerivations.Core.ParityArith

/-! # A fourth root of 63 modulo `p^K` at an inert prime `p ≡ 3 (mod 4)`

Let `p` be an odd prime with `(p−1)/2` odd, not dividing 3, such that
`x² + 7` has no root modulo `p`.

`sixty_three_half_power`: `63^((p−1)/2) ≡ 1` modulo `p`. By Euler's
criterion `7^((p−1)/2) ≡ ±1`. In the case `−1`, the number
`w = 7^((h+1)/2)`, `h = (p−1)/2`, satisfies `w² = 7·7^h ≡ −7`, a root of
`x² + 7`, which is excluded. So `7^h ≡ 1`; and `9^h = (3^h)² ≡ 1`.

`septic_fourth_root`: for every `K ≥ 1` the explicit number
`c = 63^((g+1)²)`, `g = ⌊H/2⌋`, `H = ((p−1)/2)·p^(K−1)`, satisfies
`c⁴ ≡ 63` modulo `p^K`. No iteration is used: `63^H ≡ 1` modulo `p^K`
(`teichmuller_lift_one`) and `H` is odd (`fourth_root_of_odd_order`). -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4800

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot noRoot_not_dvd)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_mul_congr2 rem_add_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.ResidueCharacter (pow_cases pow_mul)
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul' dvd_self')
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_mul)
open ModularArithmetic (odd_power fourth_root_of_odd_order teichmuller_lift_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `63^((p−1)/2) ≡ 1` modulo an odd prime `p` with `(p−1)/2` odd, `p ∤ 3` and `x² + 7`
rootless. -/
theorem sixty_three_half_power (p : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hodd : Γ ⊢[PRAAx] par p ≐ one) (m4 : Γ ⊢[PRAAx] par (half p) ≐ one)
    (three : Γ ⊢[PRAAx] neg (rem (num 3) p ≐ zero)) (miss : Γ ⊢[PRAAx] noRoot p (num 7)) :
    Γ ⊢[PRAAx] rem (pw (num 63) (half p)) p ≐ rem one p := by
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have hp1 := Common.pos_of_two_le h2
  have seven := noRoot_not_dvd pos miss
  have c7 : Γ ⊢[PRAAx] gcd p (num 7) ≐ one := gcd_prime hp seven
  have c3 : Γ ⊢[PRAAx] gcd p (num 3) ≐ one := gcd_prime hp three
  have c7' := Euler.cop_comm' h2 c7
  have c3' := Euler.cop_comm' h2 c3
  have one_rem : Γ ⊢[PRAAx] rem one p ≐ one := (Division.div_mod_of_lt hp1 h2).andE₂
  have sq1 : Γ ⊢[PRAAx] rem (pred p * pred p) p ≐ rem one p :=
    (pred_square_rem p h2).eqTrans one_rem.eqSymm
  have nine : Γ ⊢[PRAAx] rem (pw (num 3 * num 3) (half p)) p ≐ rem one p := by
    refine .orE (pow_cases hp hodd c3 c3') ?_ ?_
    · have e : ((rb p (num 3) ≐ zero) ⋏ (rem (pw (num 3) (half p)) p ≐ rem (pred p) p)) :: Γ ⊢[PRAAx]
          rem (pw (num 3) (half p)) p ≐ rem (pred p) p := Prf.hyp0.andE₂
      exact (pow_mul hp.wk e e).eqTrans sq1.wk
    · have e : ((rb p (num 3) ≐ one) ⋏ (rem (pw (num 3) (half p)) p ≐ rem one p)) :: Γ ⊢[PRAAx]
          rem (pw (num 3) (half p)) p ≐ rem one p := Prf.hyp0.andE₂
      exact (pow_mul hp.wk e e).eqTrans (congrAp2 remF (one_mul one) (.eqRefl p))
  -- the candidate root of x² + 7 in the excluded case
  let f := half (half p)
  let w := pw (num 7) (f + one)
  let x := rem w p
  have hh : Γ ⊢[PRAAx] half p ≐ two * f + one := odd_of m4
  have ww : Γ ⊢[PRAAx] w * w ≐ pw (num 7) (half p) * num 7 :=
    (pw_add (num 7) (f + one) (f + one)).eqSymm.eqTrans
      ((congrAp2 powF ((by ipra_ring : Γ ⊢[PRAAx] (f + one) + (f + one) ≐ (two * f + one) + one).eqTrans
          (congrAdd hh.eqSymm (.eqRefl one))) (.eqRefl _)).eqTrans
        ((pw_add (num 7) (half p) one).eqTrans (congrMul (.eqRefl _) (pw_one (num 7)))))
  have xx : Γ ⊢[PRAAx] rem (x * x) p ≐ rem (w * w) p :=
    rem_mul_congr2 hp1 (Division.rem_idempotent hp1) (Division.rem_idempotent hp1)
  have hx : Γ ⊢[PRAAx] lt x p := (div_mod_at (x := w) hp1).andE₂
  have nz : Γ ⊢[PRAAx] neg (rem (pw x two + num 7) p ≐ zero) := by
    have nr := miss
    unfold noRoot at nr
    ipra_specialize nr at x as nz with [hx] using [neg,rem,pw]
    exact nz
  have sqx : Γ ⊢[PRAAx] pw x two ≐ x * x :=
    (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] (two : PTm n) ≐ one + one) (.eqRefl x)).eqTrans
      ((pw_add x one one).eqTrans (congrMul (pw_one x) (pw_one x)))
  have top : Γ ⊢[PRAAx] pred p * num 7 + num 7 ≐ p * num 7 :=
    (by ipra_ring : Γ ⊢[PRAAx] pred p * num 7 + num 7 ≐ succ (pred p) * num 7).eqTrans
      (congrMul hp1.eqSymm (.eqRefl _))
  refine .orE (pow_cases hp hodd c7 c7') ?_ ?_
  · refine .botE _ ?_
    have e7 : ((rb p (num 7) ≐ zero) ⋏ (rem (pw (num 7) (half p)) p ≐ rem (pred p) p)) :: Γ ⊢[PRAAx]
        rem (pw (num 7) (half p)) p ≐ rem (pred p) p := Prf.hyp0.andE₂
    have val := (rem_add_congr hp1.wk
      ((xx.wk.eqTrans (congrAp2 remF ww.wk (.eqRefl p))).eqTrans
        (rem_mul_congr2 hp1.wk e7 (.eqRefl (rem (num 7) p))))
      (.eqRefl (rem (num 7) p))).eqTrans
        ((congrAp2 remF top.wk (.eqRefl p)).eqTrans (dvd_mul' hp1 (num 7) (dvd_self' hp1)).wk)
    exact nz.wk.impE ((congrAp2 remF (congrAdd sqx.wk (.eqRefl _)) (.eqRefl p)).eqTrans val)
  · have e7 : ((rb p (num 7) ≐ one) ⋏ (rem (pw (num 7) (half p)) p ≐ rem one p)) :: Γ ⊢[PRAAx]
        rem (pw (num 7) (half p)) p ≐ rem one p := Prf.hyp0.andE₂
    have numeq : Γ ⊢[PRAAx] (num 7 : PTm n) * (num 3 * num 3) ≐ num 63 :=
      (congrMul (.eqRefl _) (num_mul 3 3)).eqTrans (num_mul 7 9)
    exact (congrAp2 remF (congrAp2 powF (.eqRefl _) numeq.wk.eqSymm) (.eqRefl p)).eqTrans
      ((pow_mul hp.wk e7 nine.wk).eqTrans (congrAp2 remF (one_mul one) (.eqRefl p)))

/-- An explicit fourth root of 63 modulo `p^K`. -/
theorem septic_fourth_root (p K : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hodd : Γ ⊢[PRAAx] par p ≐ one) (m4 : Γ ⊢[PRAAx] par (half p) ≐ one)
    (three : Γ ⊢[PRAAx] neg (rem (num 3) p ≐ zero)) (miss : Γ ⊢[PRAAx] noRoot p (num 7))
    (hK : Γ ⊢[PRAAx] le one K) :
    let H := half p * pw p (pred K)
    let c := pw (num 63) ((half H + one) * (half H + one))
    Γ ⊢[PRAAx] rem (c * c * (c * c)) (pw p K) ≐ rem (num 63) (pw p K) := by
  intro H c
  have h2 := hp.andE₁
  have unit := teichmuller_lift_one p K (num 63) (half p) h2 hK
    (sixty_three_half_power p hp hodd m4 three miss)
  have two1 : Γ ⊢[PRAAx] rem one two ≐ one :=
    (Division.div_mod_of_lt (Common.two_pos (Γ := Γ)) (le_refl two)).andE₂
  have oddp : Γ ⊢[PRAAx] rem p two ≐ one := (Mobius.rem_par p).eqTrans hodd
  have parH : Γ ⊢[PRAAx] par H ≐ one :=
    (Mobius.rem_par H).eqSymm.eqTrans
      ((rem_mul_congr2 (Common.two_pos (Γ := Γ))
          (((Mobius.rem_par (half p)).eqTrans m4).eqTrans two1.eqSymm)
          ((odd_power p (pred K) oddp).eqTrans two1.eqSymm)).eqTrans
        ((congrAp2 remF (one_mul one) (.eqRefl two)).eqTrans two1))
  have hH : Γ ⊢[PRAAx] H ≐ one + (half H + half H) := (odd_of parH).eqTrans (by ipra_ring)
  have hP := Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two h2) K)
  exact fourth_root_of_odd_order (num 63) (pw p K) H (half H) hP hH unit

#print axioms sixty_three_half_power
#print axioms septic_fourth_root

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
