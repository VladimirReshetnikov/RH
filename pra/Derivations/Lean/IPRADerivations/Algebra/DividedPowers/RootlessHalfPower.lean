import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OddOrderFourthRoot
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Halving
import IPRADerivations.DiophantineNumberTheory.ResidueCharacter
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ResidueReflection
import IPRADerivations.Algebra.PolynomialWords.QuadraticIrreducible
import IPRADerivations.Core.ParityArith

/-! # Half powers at a prime `p ≡ 3 (mod 4)`, and fourth roots modulo `p^K`

Let `p` be an odd prime with `h = (p−1)/2` odd.

`rootless_half_power`: if `x² + δ` has no root modulo `p` and `p ∤ δ`, then
`δ^h ≡ 1`. By Euler's criterion `δ^h ≡ ±1`; in the case `−1` the number
`δ^((h+1)/2)` squares to `δ·δ^h ≡ −δ`, a root of `x² + δ`.

`square_half_power`: `(s·s)^h ≡ 1` for `p ∤ s`, with no condition on `h`.

`rootless_square_half_power` combines these facts for `δ·s²`, covering
both `48 = 3·4²` and `63 = 7·3²`.

`fourth_root_at_prime_power`: if `X^h ≡ 1` modulo `p`, then
`c = X^((g+1)²)`, `g = ⌊H/2⌋`, `H = h·p^(K−1)`, satisfies `c⁴ ≡ X` modulo
`p^K`. These are the general forms of the two steps of `septic_fourth_root`. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot noRoot_not_dvd)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_mul_congr2 rem_add_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.ResidueCharacter (pow_cases pow_mul)
open ModularArithmetic (odd_power fourth_root_of_odd_order teichmuller_lift_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The half power of a square is one. -/
theorem square_half_power (p s : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hodd : Γ ⊢[PRAAx] par p ≐ one) (cs : Γ ⊢[PRAAx] gcd p s ≐ one) :
    Γ ⊢[PRAAx] rem (pw (s * s) (half p)) p ≐ rem one p := by
  have sq := ModularArithmetic.pred_square_congr p (prime_eq_succ_pred hp)
  ipra_rcases pow_cases hp hodd cs (Euler.cop_comm' hp.andE₁ cs) as ⟨_,e⟩ | ⟨_,e⟩ with [hp,sq]
  · exact (pow_mul hp e e).eqTrans sq
  · exact (pow_mul hp e e).eqTrans (congrAp2 remF (one_mul one) (.eqRefl p))

/-- If `x² + δ` is rootless modulo `p` and `(p−1)/2` is odd, the half power of `δ` is one. -/
theorem rootless_half_power (p δ : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hodd : Γ ⊢[PRAAx] par p ≐ one) (m4 : Γ ⊢[PRAAx] par (half p) ≐ one)
    (cδ : Γ ⊢[PRAAx] gcd p δ ≐ one) (miss : Γ ⊢[PRAAx] noRoot p δ) :
    Γ ⊢[PRAAx] rem (pw δ (half p)) p ≐ rem one p := by
  have hp1 := prime_eq_succ_pred hp
  let f := half (half p)
  let w := pw δ (f + one)
  let x := rem w p
  have ex : Γ ⊢[PRAAx] (f + one) + (f + one) ≐ succ (half p) := by
    ipra_lc -natEq (odd_of m4)
  have ww : Γ ⊢[PRAAx] w * w ≐ pw δ (half p) * δ :=
    (pw_add δ (f + one) (f + one)).eqSymm.eqTrans
      ((congrAp2 powF ex (.eqRefl δ)).eqTrans (pw_succ δ (half p)))
  have xx : Γ ⊢[PRAAx] rem (pw x two) p ≐ rem (pw δ (half p) * δ) p :=
    (congrAp2 remF (Common.pw_two x) (.eqRefl p)).eqTrans
      ((rem_mul_congr2 hp1 (Division.rem_idempotent hp1) (Division.rem_idempotent hp1)).eqTrans
        (congrAp2 remF ww (.eqRefl p)))
  have hx : Γ ⊢[PRAAx] lt x p := (div_mod_at (x := w) hp1).andE₂
  unfold noRoot at miss
  ipra_specialize miss at x as nz with [hx] using [neg,rem,pw]
  have top : Γ ⊢[PRAAx] pred p * δ + δ ≐ p * δ := by ipra_lc -𝔞 δ * natEq hp1
  ipra_rcases pow_cases hp hodd cδ (Euler.cop_comm' hp.andE₁ cδ) as ⟨_,e⟩ | ⟨_,e⟩
    with [hp1,nz,xx,top]
  · refine .botE _ (nz.impE ?_)
    have sq := xx.eqTrans (rem_mul_congr2 hp1 e (.eqRefl (rem δ p)))
    exact (rem_add_congr hp1 sq (.eqRefl (rem δ p))).eqTrans
      ((congrAp2 remF top (.eqRefl p)).eqTrans (ModularArithmetic.remainder_multiple p δ hp1))
  · exact e

/-- Multiplying the rootless parameter by a unit square preserves its half power. -/
theorem rootless_square_half_power (p δ s X : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hodd : Γ ⊢[PRAAx] par p ≐ one) (m4 : Γ ⊢[PRAAx] par (half p) ≐ one)
    (miss : Γ ⊢[PRAAx] noRoot p δ) (cs : Γ ⊢[PRAAx] gcd p s ≐ one)
    (split : Γ ⊢[PRAAx] X ≐ δ * (s * s)) :
    Γ ⊢[PRAAx] rem (pw X (half p)) p ≐ rem one p := by
  have cδ := gcd_prime hp (noRoot_not_dvd (le_trans Common.one_le_two hp.andE₁) miss)
  have left := rootless_half_power p δ hp hodd m4 cδ miss
  have right := square_half_power p s hp hodd cs
  exact (congrAp2 remF (congrAp2 powF (.eqRefl _) split) (.eqRefl p)).eqTrans
    ((pow_mul hp left right).eqTrans (congrAp2 remF (one_mul one) (.eqRefl p)))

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
  have two1 : Γ ⊢[PRAAx] rem one two ≐ one := Euler.rem_small (le_refl two) (le_refl two)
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
#print axioms rootless_square_half_power
#print axioms fourth_root_at_prime_power

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
