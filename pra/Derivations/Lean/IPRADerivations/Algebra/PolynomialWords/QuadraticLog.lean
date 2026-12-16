import IPRADerivations.Algebra.PolynomialWords.QuadraticIrreducible
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimitiveLog

/-! # Logarithms detected by a rootless quadratic

If X²+c has no residue root, any representative of −c is a
unit with odd primitive logarithm. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Algebra.PolynomialWords

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open ModularArithmetic
open Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_sub' dvd_mul')
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem noRoot_log (p c a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ns : Γ ⊢[PRAAx] noRoot p c) (ha : Γ ⊢[PRAAx] dvd p (a + c)) :
    Γ ⊢[PRAAx] neg (dvd p a) ⋏ par (primitiveLog p a) ≐ one := by
  have pos := prime_eq_succ_pred hp
  have unit := noRoot_not_dvd (le_trans Common.one_le_two hp.andE₁) ns
  have ha' := dvd_congr (add_comm a c) ha
  have live : Γ ⊢[PRAAx] neg (dvd p a) := .impI (unit.wk.impE (dvd_sub' pos.wk ha'.wk .hyp0))
  let g := primitiveSeed p
  let e := primitiveLog p a
  let x := pw g (half e)
  have small := (Combinatorics.LegendreDigits.dm pos x).andE₂
  unfold noRoot at ns
  ipra_specialize ns at (rem x p) as miss with [small] using [neg,rem,pw]
  have hit := (primitive_log p a hp live).andE₂
  refine .andI live (.orE (par_cases e) ?_ Prf.hyp0)
  have even : (par e ≐ zero) :: Γ ⊢[PRAAx] half e * two ≐ e :=
    (mul_comm _ _).eqTrans (even_of Prf.hyp0).eqSymm
  have sq := (pw_pow g (half e) two).eqTrans (congrAp2 powF even (.eqRefl _))
  have reduce := Order.pw_rem_congr pos (Euler.rem_rem hp.andE₁ x) two
  have root := reduce.wk.eqTrans ((congrAp2 remF sq (.eqRefl _)).eqTrans hit.wk)
  exact .botE _ (miss.wk.impE ((rem_add_congr pos.wk root (.eqRefl _)).eqTrans ha.wk))

theorem noRoot_log_negative (p k c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one k) (ns : Γ ⊢[PRAAx] noRoot p c) :
    let a := pred (pw p k) * c
    Γ ⊢[PRAAx] neg (dvd p a) ⋏ par (primitiveLog p a) ≐ one := by
  have pos := Common.pos_of_one_le (le_trans (le_trans Common.one_le_two hp.andE₁) (le_base_pw hk))
  have split := (congrMul pos (.eqRefl c)).eqTrans (succ_mul _ _)
  exact noRoot_log _ _ _ hp ns (dvd_congr split
    (dvd_mul' (prime_eq_succ_pred hp) c (base_divides_power _ _ hp.andE₁ hk)))

#print axioms noRoot_log
#print axioms noRoot_log_negative

end LeanProofs.IPRA.Algebra.PolynomialWords
