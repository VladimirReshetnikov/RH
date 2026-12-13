import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitRadical
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitConjugates

/-! The two distinct evaluations of the ordinary quadratic order modulo p². Their sum is 1, their product is 2310, and the roots are separated already modulo p. -/

set_option autoImplicit false
set_option maxHeartbeats 230000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr rem_mul_congr2)
open LeanProofs.IPRA.Foundations.ChineseRemainder (eq_add_quo_of_rem_eq rem_eq_of_eq)
variable {d t E : PTm n}

variable {M H z : PTm n}

theorem square_positive (hp : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] p*p ≐ succ (pred (p*p)) :=
  Common.pos_mul (prime_eq_succ_pred hp) (prime_eq_succ_pred hp)

def halfUnit (p q : PTm n) := one+num 9239*multiplier p q*(p+one)
def alpha (p q : PTm n) := positive (halfUnit p q) (radical p q)
def beta (p q : PTm n) := negative (p*p) (halfUnit p q) (radical p q)

ipra_subst halfUnit [subst_multiplier]
ipra_subst alpha [subst_positive,subst_halfUnit,subst_radical]
ipra_subst beta [subst_negative,subst_halfUnit,subst_radical]

theorem double_half (hq : Γ ⊢[PRAAx] le one q) (a : Γ ⊢[PRAAx] rem p (progression q) ≐ one) :
    Γ ⊢[PRAAx] two*halfUnit p q ≐ p*p+one := by
  unfold halfUnit
  ipra_lc -𝔞 (p+one) * natEq (progression_factor hq a)

theorem roots (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le one q)
    (a : Γ ⊢[PRAAx] rem p (progression q) ≐ one) :
    Γ ⊢[PRAAx] (rem (alpha p q+beta p q) (p*p) ≐ rem one (p*p)) ⋏
      (rem (alpha p q*beta p q) (p*p) ≐ rem (num 2310) (p*p)) :=
  let u := square_positive hp
  let h := double_half hq a
  .andI (conjugate_sum u h _) (conjugate_product u h (radical_square hp hq a))

theorem reduce_square (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] rem x (p*p) ≐ rem y (p*p)) :
    Γ ⊢[PRAAx] rem x p ≐ rem y p :=
  let u := prime_eq_succ_pred hp
  let v := square_positive hp
  (Division.rem_rem_of_mul u v (.eqRefl _)).eqSymm.eqTrans
    ((congrAp2 remF h (.eqRefl _)).eqTrans (Division.rem_rem_of_mul u v (.eqRefl _)))

theorem radical_unit (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le one q)
    (a : Γ ⊢[PRAAx] rem p (progression q) ≐ one) :
    Γ ⊢[PRAAx] neg (rem (radical p q) p ≐ zero) := by
  have u := prime_eq_succ_pred hp
  have d := reduce_square hp ((radical_square hp hq a).eqTrans (rem_zero (p*p)).eqSymm)
  have l := above_disc hp hq a
  refine .impI ?_
  have h := dvd_mul' (x := radical p q) u.wk (radical p q) Prf.hyp0
  have e := (rem_add_congr u.wk (h.eqTrans (rem_zero p).eqSymm) (.eqRefl (rem (num 9239) p))).eqTrans
    ((congrAp2 remF (zero_add _) (.eqRefl _)).eqTrans (Euler.rem_small hp.andE₁.wk l.wk))
  exact lt_zero_absurd _ (le_congr (.eqRefl _) (e.eqSymm.eqTrans (d.wk.eqTrans (rem_zero _)))
    (le_trans Common.one_le_two disc_prime.andE₁))

theorem roots_separated (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le one q)
    (a : Γ ⊢[PRAAx] rem p (progression q) ≐ one) :
    Γ ⊢[PRAAx] neg (rem (alpha p q) p ≐ rem (beta p q) p) := by
  have r := reduce_square hp (conjugate_difference (square_positive hp) (double_half hq a) (radical p q))
  have u := prime_eq_succ_pred hp
  refine .impI ((radical_unit hp hq a).wk.impE ?_)
  have h := (Prf.hyp0 : (rem (alpha p q) p ≐ rem (beta p q) p) :: Γ ⊢[PRAAx] _).eqSymm.eqTrans r.wk
  exact (congrAp2 remF (.eqRefl _) u.wk).eqTrans
    (Foundations.ChineseRemainder.dvd_of_rem_eq
      ((congrAp2 remF (.eqRefl _) u.wk.eqSymm).eqTrans
        (h.eqTrans (congrAp2 remF (.eqRefl _) u.wk))))

#print axioms roots
#print axioms roots_separated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
