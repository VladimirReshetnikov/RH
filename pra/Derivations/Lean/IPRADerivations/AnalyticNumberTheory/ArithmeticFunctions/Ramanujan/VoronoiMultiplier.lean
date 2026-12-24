import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonUnitFactor
import IPRADerivations.Core.CongruenceTactic
import IPRADerivations.Core.EuclidLemma
import IPRADerivations.Core.InductTactics
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! # Choosing the Voronoi multiplier at a prime

Choose 1+N unless p divides it, in which case choose 1+2N.
No prime divides both, since twice the first exceeds the second
by one. The choice works for every exponent and every power of p. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.VoronoiFactors

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_pow_right)
open NewtonUnitMatrix (detFactor twistFactor)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N p : PTm n}

def multiplier (N p : PTm n) := one + N * (one + eqb (rem (one+N) p) zero)
ipra_subst multiplier [rem,subst_ap2]

private theorem multiplier_of_dvd (h : Γ ⊢[PRAAx] dvd p (one+N)) :
    Γ ⊢[PRAAx] multiplier N p ≐ one+two*N := by
  ipra_lc [multiplier] 𝔞 N * natEq (eqb_of_eq h)

private theorem multiplier_of_not_dvd (h : Γ ⊢[PRAAx] neg (dvd p (one+N))) :
    Γ ⊢[PRAAx] multiplier N p ≐ one+N := by
  ipra_lc [multiplier] 𝔞 N * natEq (eqb_of_ne h)

theorem multiplier_coprime (N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] gcd (multiplier N p) p ≐ one := by
  refine Gcd.coprime_symm (gcd_prime hp ?_)
  have bad := Common.not_dvd_one hp.andE₁
  ipra_cases (eq_or_ne (rem (one+N) p) zero) as [hit,miss] with [bad]
  · refine .impI (bad.wk.impE (dvd_sub_all ?_ (dvd_congr (multiplier_of_dvd hit).wk .hyp0)))
    exact dvd_congr (by ipra_ring) (dvd_mul_all two hit.wk)
  · exact .impI (miss.wk.impE (dvd_congr (multiplier_of_not_dvd miss).wk .hyp0))

theorem multiplier_power (N k : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] gcd (multiplier N p) (pw p k) ≐ one :=
  coprime_pow_right (multiplier_coprime N hp) k

theorem multiplier_dvd (N p e : PTm n) :
    Γ ⊢[PRAAx] dvd (A (multiplier N p) e) (twistFactor N e) := by
  have both := dvd_X (Γ := Γ) N e (detFactor N e)
  ipra_cases (eq_or_ne (rem (one+N) p) zero) as [hit,miss] with [both]
  · refine dvd_congr_left ?_ both.andE₂.andE₁
    ipra_congr_app A [(multiplier_of_dvd hit).eqSymm,.eqRefl e] using [subst_A]
  · refine dvd_congr_left ?_ both.andE₁
    ipra_congr_app A [(multiplier_of_not_dvd miss).eqSymm,.eqRefl e] using [subst_A]

theorem multiplier_spec (e : PTm n) (hn : Γ ⊢[PRAAx] le one N) (hp : Γ ⊢[PRAAx] prime p) :
    let c := multiplier N p
    Γ ⊢[PRAAx] le two c ⋏ (rem c N ≐ rem one N) ⋏ (gcd c p ≐ one) ⋏
      dvd (A c e) (twistFactor N e) := by
  dsimp only
  have residue : Γ ⊢[PRAAx] rem (multiplier N p) N ≐ rem one N :=
    Division.rem_add_mul one N (one + eqb (rem (one+N) p) zero)
  refine ipra_and [?_, residue, multiplier_coprime N hp, multiplier_dvd N p e]
  ipra_le [multiplier] sl hn + 𝔞 N * 𝔞 (eqb (rem (one+N) p) zero)

#print axioms subst_multiplier
#print axioms multiplier_coprime
#print axioms multiplier_power
#print axioms multiplier_dvd
#print axioms multiplier_spec

end LeanProofs.IPRA.AnalyticNumberTheory.VoronoiFactors
