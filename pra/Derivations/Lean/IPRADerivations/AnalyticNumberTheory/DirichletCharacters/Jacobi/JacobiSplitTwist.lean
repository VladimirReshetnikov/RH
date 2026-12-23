import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.TwistPrimeReciprocity
import IPRADerivations.DiophantineNumberTheory.FermatTwoSquares
import IPRADerivations.Foundations.ChineseRemainder

/-! # Prime divisors of twice the successor of a twist prime

For d prime and seven modulo eight, every prime dividing 2(d+1)
has positive quadratic character modulo d. This includes two. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiCharacter

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.FermatTwoSquares (odd_of_prime_ne_two)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_eq_of_eq)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d : PTm n}

theorem split_of_dvd_twice (hd : Γ ⊢[PRAAx] prime d) (res : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (hp : Γ ⊢[PRAAx] prime p) (div : Γ ⊢[PRAAx] dvd p (two*(d+one))) :
    Γ ⊢[PRAAx] inst2 quadP p d ≐ one := by
  refine (prime_parts d p hd).andE₁.eqSymm.eqTrans ?_
  ipra_cases (eq_or_ne p two) as [small,odd] with [hd,res,hp,div]
  · ipra_rw [small] using [subst_positive]
    exact (TwistPrimeResidues.two_parts_at_class d hd res).andE₁
  have large := Order.lt_of_le_of_ne hp.andE₁ (Order.ne_symm odd)
  have hit : (neg (p ≐ two) :: Γ) ⊢[PRAAx] dvd p (d+one) :=
    .orE (euclid_lemma_at hp div) (.botE _ ((Common.not_dvd_of_lt Common.one_le_two large).impOpen)) .hyp0
  have pos := Common.pos_of_two_le hp.andE₁
  have same : (neg (p ≐ two) :: Γ) ⊢[PRAAx] rem (pred p*d) p ≐ rem one p := by
    apply rem_eq_of_eq pos (k₁ := quo (d+one) p) (k₂ := d)
    ipra_lc -𝔞 d * natEq pos - natEq (factor_of_dvd hit)
  have reflected := TwistPrimeReciprocity.reflected_at_prime p d hp hd (odd_of_prime_ne_two hp odd) res
  have a := (remainder_parts p (pred p*d) pos).andE₁
  ipra_rw [same] at a using [subst_positive]
  exact reflected.andE₁.eqTrans (a.eqSymm.eqTrans
    ((prime_parts p (rem one p) hp).andE₁.eqTrans (quad_oneP hp)))

theorem nonsplit_prime_cases (hd : Γ ⊢[PRAAx] prime d) (hp : Γ ⊢[PRAAx] prime p)
    (off : Γ ⊢[PRAAx] neg (inst2 quadP p d ≐ one)) :
    Γ ⊢[PRAAx] (p ≐ d) ⋎ (neg (p ≐ d) ⋏ inst2 quadM p d ≐ one) := by
  ipra_cases (eq_or_ne p d) as [same,distinct] with [hp,hd,off]
  · exact .orI₁ same
  have sum := (qc_quad_split p d).eqTrans (eqb_of_eq (Gcd.gcd_distinct_primes hp hd distinct))
  have small := Order.lt_of_le_of_ne (le_congr (.eqRefl _) sum (le_add_right _ _)) off
  have z := le_antisymm (Order.le_of_lt_succ small) (zero_le _)
  exact .orI₂ (.andI distinct ((zero_add _).eqSymm.eqTrans ((congrAdd z.eqSymm (.eqRefl _)).eqTrans sum)))

#print axioms split_of_dvd_twice
#print axioms nonsplit_prime_cases

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiCharacter
