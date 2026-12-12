import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.PrimeField
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OrderPower

/-! Reduce the numerical binomial coefficients to constant
words. Pascal's identity becomes addition in the polynomial
field, and the interior entries of the p-th row are zero. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_zero' binom_self' pascal_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def choose (p m i : PTm n) := rem (binom m i) p
ipra_subst choose [binom,bden,Analysis.Products.fact,quo,rem,subst_ap2]

variable {p d H m i : PTm n}

theorem choose_lt (h : Γ ⊢[PRAAx] valid p d H) (m i : PTm n) :
    Γ ⊢[PRAAx] lt (choose p m i) (pw p d) :=
  lt_of_lt_of_le (div_mod_at (Common.pos_of_one_le (pos h))).andE₂ (le_base_pw h.andE₂.andE₁)

theorem choose_first (h : Γ ⊢[PRAAx] valid p d H) (m : PTm n) :
    Γ ⊢[PRAAx] choose p m zero ≐ one :=
  (congrAp2 remF (binom_zero' m) (.eqRefl p)).eqTrans (OrderPower.rem_one_small (base h))

theorem choose_last (h : Γ ⊢[PRAAx] valid p d H) (m : PTm n) :
    Γ ⊢[PRAAx] choose p m m ≐ one :=
  (congrAp2 remF (binom_self' m) (.eqRefl p)).eqTrans (OrderPower.rem_one_small (base h))

theorem choose_step (h : Γ ⊢[PRAAx] valid p d H) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] choose p (succ m) (succ i) ≐ plus p d (choose p m i) (choose p m (succ i)) := by
  have hp := Common.pos_of_one_le (pos h)
  refine (congrAp2 remF (pascal_at hi) (.eqRefl p)).eqTrans ((rem_add_rems _ _ hp).eqTrans ?_)
  exact (padd_low_word (pos h) (div_mod_at hp).andE₂ (div_mod_at hp).andE₂
    (le_trans h.andE₂.andE₁ (fits d))).eqSymm

theorem choose_prime (h : Γ ⊢[PRAAx] valid p d H) (hi : Γ ⊢[PRAAx] lt i (pred p)) :
    Γ ⊢[PRAAx] choose p p (succ i) ≐ zero :=
  Fermat.prime_dvd_binom (prime_of_test h.andE₁) (Common.pos_of_one_le (pos h)) hi

#print axioms choose_step
#print axioms choose_prime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
