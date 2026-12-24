import IPRADerivations.DiophantineNumberTheory.CoprimeFactor
import IPRADerivations.DiophantineNumberTheory.NormTransfer

/-! # Preserving a coprime factor under a norm identity

If t u h = uᵐ b and t is coprime to both u and h, then t divides b
and the new quotient divides h. For t ≥ 2, coprimality rules out h = 0. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.DiophantineNumberTheory.CoprimePerturbation

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.CoprimeFactor (good)

variable {n : ℕ} {Γ : List (Fm PTm n)} {t u m h b : PTm n}

theorem positive_of_coprime (ht : Γ ⊢[PRAAx] le two t)
    (clean : Γ ⊢[PRAAx] gcd t h ≐ one) : Γ ⊢[PRAAx] le one h := by
  refine .orE (zero_or_succ h) ?_ (Common.one_le_of_pos Prf.hyp0)
  have e : (h ≐ zero) :: Γ ⊢[PRAAx] one ≐ t :=
    clean.wk.eqSymm.eqTrans ((Gcd.congrGcd (.eqRefl t) Prf.hyp0).eqTrans (Gcd.gcd_zero_right t))
  exact lt_irrefl t _ (lt_congr e (.eqRefl t) ht.wk)

theorem good_of_pos (ht : Γ ⊢[PRAAx] le one t) (hu : Γ ⊢[PRAAx] le one u)
    (hm : Γ ⊢[PRAAx] le one m) (hh : Γ ⊢[PRAAx] le one h)
    (cop : Γ ⊢[PRAAx] gcd t u ≐ one) (eq : Γ ⊢[PRAAx] t*u*h ≐ pw u m*b)
    (clean : Γ ⊢[PRAAx] gcd t h ≐ one) : Γ ⊢[PRAAx] good t b := by
  have split := NormTransfer.factors ht hu hm cop eq
  have pos := Coprime.pos_of_eq_mul (Common.pos_of_one_le hh) (split.andE₂.eqTrans (mul_comm _ _))
  exact ipra_and [ht, Common.one_le_of_pos pos, split.andE₁,
    Gcd.coprime_divisors clean (dvd_refl t) (dvd_of_multiple split.andE₂)]

theorem good_of_two (ht : Γ ⊢[PRAAx] le two t) (hu : Γ ⊢[PRAAx] le one u)
    (hm : Γ ⊢[PRAAx] le one m) (cop : Γ ⊢[PRAAx] gcd t u ≐ one)
    (eq : Γ ⊢[PRAAx] t*u*h ≐ pw u m*b) (clean : Γ ⊢[PRAAx] gcd t h ≐ one) :
    Γ ⊢[PRAAx] good t b :=
  good_of_pos (le_trans Common.one_le_two ht) hu hm (positive_of_coprime ht clean) cop eq clean

#print axioms positive_of_coprime
#print axioms good_of_pos
#print axioms good_of_two

end LeanProofs.IPRA.DiophantineNumberTheory.CoprimePerturbation
