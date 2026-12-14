import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.RSA

/-! # Normalizing a weighted frame modulo a prime

For a frame of size `m` with `m*r = b*b`, scaling its
vectors by the inverse of `b*k` and their weights by `r*k*k` makes the
diagonal coefficient one. The formula includes the prime two. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def frameInverse (p b k : PTm n) := pw (b*k) (monus p two)
ipra_subst frameInverse [pw]

theorem frame_inverse (p b k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hb : Γ ⊢[PRAAx] neg (dvd p b)) (hk : Γ ⊢[PRAAx] neg (dvd p k)) :
    Γ ⊢[PRAAx] rem (b*k*frameInverse p b k) p ≐ one := by
  have hbk : Γ ⊢[PRAAx] neg (dvd p (b*k)) :=
    .impI (.orE (euclid_lemma_at hp.wk Prf.hyp0)
      (hb.wk.wk.impE Prf.hyp0) (hk.wk.wk.impE Prf.hyp0))
  have e := (congrPred (prime_eq_succ_succ hp)).eqTrans (pred_succ _)
  have h1 := (Division.div_mod_of_lt (x := one) (prime_eq_succ_pred hp) hp.andE₁).andE₂
  refine Prf.eqTrans ?_ ((RSA.fermat_unit_at hp hbk).eqTrans h1)
  exact congrAp2 remF ((mul_comm _ _).eqTrans
    ((pw_succ _ _).eqSymm.eqTrans (congrPw (.eqRefl _) e.eqSymm))) (.eqRefl _)

/-- The square identity needs only an inverse modulo the chosen modulus. -/
theorem frame_normalization_of_inverse (p m r b k a : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hs : Γ ⊢[PRAAx] m*r ≐ b*b) (hi : Γ ⊢[PRAAx] rem (b*k*a) p ≐ one) :
    Γ ⊢[PRAAx] rem (m*(r*(k*k))*(a*a)) p ≐ one := by
  have pos := Common.pos_of_one_le (le_trans Common.one_le_two hp)
  have h1 := (Division.div_mod_of_lt (x := one) pos hp).andE₂
  have unit := hi.eqTrans h1.eqSymm
  have sq : Γ ⊢[PRAAx] m*(r*(k*k))*(a*a) ≐ b*k*a*(b*k*a) := by
    ipra_lc 𝔞 k * 𝔞 k * 𝔞 a * 𝔞 a * natEq hs
  refine (congrAp2 remF sq (.eqRefl _)).eqTrans ?_
  exact (rem_mul_congr_both pos unit unit).eqTrans
    ((congrAp2 remF (one_mul one) (.eqRefl _)).eqTrans h1)

theorem frame_normalization (p m r b k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] m*r ≐ b*b)
    (hb : Γ ⊢[PRAAx] neg (dvd p b)) (hk : Γ ⊢[PRAAx] neg (dvd p k)) :
    Γ ⊢[PRAAx] rem (m*(r*(k*k))*(frameInverse p b k*frameInverse p b k)) p ≐ one :=
  frame_normalization_of_inverse p m r b k _ hp.andE₁ hs (frame_inverse p b k hp hb hk)

#print axioms frame_inverse
#print axioms frame_normalization_of_inverse
#print axioms frame_normalization

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
