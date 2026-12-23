import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ResidueMasks
import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeCriteria.PowerResidue
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.InductTactics

/-! # Lifting units from the residue class of one

Every unit modulo q divides a representative of one modulo q.
Thus testing this one class suffices to lift all units to D. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ResidueMasks

open_ipra
open PowerResidue (inv inv_spec_of_pos)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a p q D : PTm n}

theorem lift_coprime (hq : Γ ⊢[PRAAx] le one q) (rows : Γ ⊢[PRAAx] unitRows q D)
    (cop : Γ ⊢[PRAAx] gcd a q ≐ one) :
    Γ ⊢[PRAAx] gcd a D ≐ one := by
  have e := inv_spec_of_pos (Common.pos_of_one_le hq) cop
  have h : Γ ⊢[PRAAx] gcd (a * inv a q) D ≐ one := by
    ipra_elim rows at (a * inv a q) with [e] using [unitRows,rem,subst_ap2,↓Gcd.subst_gcd]
  exact Gcd.coprime_divisors h (dvd_of_multiple (.eqRefl _)) (dvd_refl D)

theorem prime_divisor (hq : Γ ⊢[PRAAx] le one q) (rows : Γ ⊢[PRAAx] unitRows q D)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hit : Γ ⊢[PRAAx] dvd p D) :
    Γ ⊢[PRAAx] dvd p q := by
  ipra_cases (eq_or_ne (rem q p) zero) as [yes,no] with [hq,rows,hp,hit]
  · exact yes
  have cop := lift_coprime hq rows (gcd_prime hp no)
  exact .botE _ ((Common.not_dvd_one hp.andE₁).impE
    (dvd_congr cop (gcd_greatest_of_dvd (dvd_refl p) hit)))

#print axioms lift_coprime
#print axioms prime_divisor

end LeanProofs.IPRA.AnalyticNumberTheory.ResidueMasks
