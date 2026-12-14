import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.RootDegree

/-! Choose a multiple of the multiplicative order that meets a width bound. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (ord order_cong)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_pow_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def paddedDegree (p m I : PTm n) := ord p m * I
ipra_subst paddedDegree [ord,LeanProofs.IPRA.AnalyticNumberTheory.Order.mu,
  Search.mu,LeanProofs.IPRA.AnalyticNumberTheory.Totient.phi,subst_ap2]

variable {p m I : PTm n}

theorem padded_degree (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (cop : Γ ⊢[PRAAx] gcd p m ≐ one) (hI : Γ ⊢[PRAAx] le one I) :
    Γ ⊢[PRAAx] le I (paddedDegree p m I) ⋏ dvd m (size p (paddedDegree p m I)) := by
  have width : Γ ⊢[PRAAx] le I (paddedDegree p m I) :=
    le_congr (one_mul I) (.eqRefl _) (mul_le_mul_right I (Common.one_le_succ _))
  refine .andI width (size_divisible hp (le_trans hI width) hm ?_)
  have pos := Common.pos_of_one_le hm
  exact (congrAp2 remF (pw_pow p (ord p m) I).eqSymm (.eqRefl m)).eqTrans
    ((rem_pow_congr pos (order_cong cop pos) I).eqTrans
      (congrAp2 remF (pw_base_one I) (.eqRefl m)))

theorem padded_degree_of_unit (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (nd : Γ ⊢[PRAAx] neg (dvd p m)) (hI : Γ ⊢[PRAAx] le one I) :
    Γ ⊢[PRAAx] le I (paddedDegree p m I) ⋏ dvd m (size p (paddedDegree p m I)) :=
  padded_degree hp hm (gcd_prime hp nd) hI

#print axioms subst_paddedDegree
#print axioms padded_degree
#print axioms padded_degree_of_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
