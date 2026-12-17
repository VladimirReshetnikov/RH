import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OddOrderFourthRoot
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OddPower
import IPRADerivations.DiophantineNumberTheory.ResidueCharacter
import IPRADerivations.Algebra.DividedPowers.SepticZeta
import IPRADerivations.Algebra.PolynomialWords.QuadraticIrreducible
import IPRADerivations.Core.ParityArith

/-! # Half powers at a prime `p ≡ 3 (mod 4)`, and fourth roots modulo `p^K`

Let `p` be an odd prime with `h = (p−1)/2` odd.

`rootless_half_power`: if `x² + δ` has no root modulo `p` and `p ∤ δ`, then
`δ^h ≡ 1`. By Euler's criterion `δ^h ≡ ±1`; in the case `−1` the number
`δ^((h+1)/2)` squares to `δ·δ^h ≡ −δ`, a root of `x² + δ`.

`square_half_power`: `(s·s)^h ≡ 1` for `p ∤ s`, with no condition on `h`.

`fourth_root_at_prime_power`: if `X^h ≡ 1` modulo `p`, then
`c = X^((g+1)²)`, `g = ⌊H/2⌋`, `H = h·p^(K−1)`, satisfies `c⁴ ≡ X` modulo
`p^K`. These are the general forms of the two steps of `septic_fourth_root`. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4800

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_mul_congr2 rem_add_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.ResidueCharacter (pow_cases pow_mul)
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul' dvd_self')
open ModularArithmetic (odd_power fourth_root_of_odd_order teichmuller_lift_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The half power of a square is one. -/
theorem square_half_power (p s : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hodd : Γ ⊢[PRAAx] par p ≐ one) (cs : Γ ⊢[PRAAx] gcd p s ≐ one) :
    Γ ⊢[PRAAx] rem (pw (s * s) (half p)) p ≐ rem one p := by
  have h2 := hp.andE₁
  have hp1 := Common.pos_of_two_le h2
  have cs' := Euler.cop_comm' h2 cs
  have one_rem : Γ ⊢[PRAAx] rem one p ≐ one := (Division.div_mod_of_lt hp1 h2).andE₂
  have sq1 : Γ ⊢[PRAAx] rem (pred p * pred p) p ≐ rem one p :=
    (pred_square_rem p h2).eqTrans one_rem.eqSymm
  refine .orE (pow_cases hp hodd cs cs') ?_ ?_
  · have e : ((rb p s ≐ zero) ⋏ (rem (pw s (half p)) p ≐ rem (pred p) p)) :: Γ ⊢[PRAAx]
        rem (pw s (half p)) p ≐ rem (pred p) p := Prf.hyp0.andE₂
    exact (pow_mul hp.wk e e).eqTrans sq1.wk
  · have e : ((rb p s ≐ one) ⋏ (rem (pw s (half p)) p ≐ rem one p)) :: Γ ⊢[PRAAx]
        rem (pw s (half p)) p ≐ rem one p := Prf.hyp0.andE₂
    exact (pow_mul hp.wk e e).eqTrans (congrAp2 remF (one_mul one) (.eqRefl p))

/-- If `x² + δ` is rootless modulo `p` and `(p−1)/2` is odd, the half power of `δ` is one. -/
theorem rootless_half_power (p δ : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hodd : Γ ⊢[PRAAx] par p ≐ one) (m4 : Γ ⊢[PRAAx] par (half p) ≐ one)
    (cδ : Γ ⊢[PRAAx] gcd p δ ≐ one) (miss : Γ ⊢[PRAAx] noRoot p δ) :
    Γ ⊢[PRAAx] rem (pw δ (half p)) p ≐ rem one p := by
  have h2 := hp.andE₁
  have hp1 := Common.pos_of_two_le h2
  have cδ' := Euler.cop_comm' h2 cδ
  let f := half (half p)
  let w := pw δ (f + one)
  let x := rem w p
  have hh : Γ ⊢[PRAAx] half p ≐ two * f + one := odd_of m4
  have ww : Γ ⊢[PRAAx] w * w ≐ pw δ (half p) * δ :=
    (pw_add δ (f + one) (f + one)).eqSymm.eqTrans
      ((congrAp2 powF ((by ipra_ring : Γ ⊢[PRAAx] (f + one) + (f + one) ≐ (two * f + one) + one).eqTrans
          (congrAdd hh.eqSymm (.eqRefl one))) (.eqRefl _)).eqTrans
        ((pw_add δ (half p) one).eqTrans (congrMul (.eqRefl _) (pw_one δ))))
  have xx : Γ ⊢[PRAAx] rem (x * x) p ≐ rem (w * w) p :=
    rem_mul_congr2 hp1 (Division.rem_idempotent hp1) (Division.rem_idempotent hp1)
  have hx : Γ ⊢[PRAAx] lt x p := (div_mod_at (x := w) hp1).andE₂
  have nz : Γ ⊢[PRAAx] neg (rem (pw x two + δ) p ≐ zero) := by
    have nr := miss
    unfold noRoot at nr
    ipra_specialize nr at x as nz with [hx] using [neg,rem,pw]
    exact nz
  have sqx : Γ ⊢[PRAAx] pw x two ≐ x * x :=
    (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] (two : PTm n) ≐ one + one) (.eqRefl x)).eqTrans
      ((pw_add x one one).eqTrans (congrMul (pw_one x) (pw_one x)))
  have top : Γ ⊢[PRAAx] pred p * δ + δ ≐ p * δ :=
    (by ipra_ring : Γ ⊢[PRAAx] pred p * δ + δ ≐ succ (pred p) * δ).eqTrans
      (congrMul hp1.eqSymm (.eqRefl _))
  refine .orE (pow_cases hp hodd cδ cδ') ?_ ?_
  · refine .botE _ ?_
    have e : ((rb p δ ≐ zero) ⋏ (rem (pw δ (half p)) p ≐ rem (pred p) p)) :: Γ ⊢[PRAAx]
        rem (pw δ (half p)) p ≐ rem (pred p) p := Prf.hyp0.andE₂
    have val := (rem_add_congr hp1.wk
      ((xx.wk.eqTrans (congrAp2 remF ww.wk (.eqRefl p))).eqTrans
        (rem_mul_congr2 hp1.wk e (.eqRefl (rem δ p))))
      (.eqRefl (rem δ p))).eqTrans
        ((congrAp2 remF top.wk (.eqRefl p)).eqTrans (dvd_mul' hp1 δ (dvd_self' hp1)).wk)
    exact nz.wk.impE ((congrAp2 remF (congrAdd sqx.wk (.eqRefl _)) (.eqRefl p)).eqTrans val)
  · exact Prf.hyp0.andE₂

/-- A fourth root modulo `p^K` of a number whose half power is one modulo `p`. -/
theorem fourth_root_at_prime_power (p K X : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hodd : Γ ⊢[PRAAx] par p ≐ one) (m4 : Γ ⊢[PRAAx] par (half p) ≐ one)
    (hK : Γ ⊢[PRAAx] le one K)
    (unit : Γ ⊢[PRAAx] rem (pw X (half p)) p ≐ rem one p) :
    let H := half p * pw p (pred K)
    let c := pw X ((half H + one) * (half H + one))
    Γ ⊢[PRAAx] rem (c * c * (c * c)) (pw p K) ≐ rem X (pw p K) := by
  intro H c
  have h2 := hp.andE₁
  have lifted := teichmuller_lift_one p K X (half p) h2 hK unit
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
  exact fourth_root_of_odd_order X (pw p K) H (half H) hP hH lifted

#print axioms square_half_power
#print axioms rootless_half_power
#print axioms fourth_root_at_prime_power

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
