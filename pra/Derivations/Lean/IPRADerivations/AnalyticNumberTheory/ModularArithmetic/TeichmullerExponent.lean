import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TeichmullerPrecision
import IPRADerivations.Core.PredecessorBounds

/-! # Evaluating residue powers at higher precision

For k ≥ 1 the exponent q^(k−1)e turns congruence modulo q into
congruence modulo q^k. When q is prime the value modulo q is still
the original e-th power. Both statements include zero residues. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_pow_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q k a b e : PTm n}

def liftExponent (q k e : PTm n) := pw q (pred k) * e
ipra_subst liftExponent [pw,subst_ap2]

theorem lift_positive (k : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (he : Γ ⊢[PRAAx] le one e) : Γ ⊢[PRAAx] le one (liftExponent q k e) :=
  Common.one_le_mul _ _ (pw_one_le (le_trans Common.one_le_two hq) _) he

theorem lift_congr (e : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hk : Γ ⊢[PRAAx] le one k) (h : Γ ⊢[PRAAx] rem a q ≐ rem b q) :
    Γ ⊢[PRAAx] rem (pw a (liftExponent q k e)) (pw q k) ≐
      rem (pw b (liftExponent q k e)) (pw q k) := by
  have pos := Common.pos_pw (Common.pos_of_two_le hq) k
  refine (rem_of_eq (pw_pow _ _ _).eqSymm).eqTrans ?_
  exact (rem_pow_congr pos (teichmuller_congr q k a b hq hk h) e).eqTrans (rem_of_eq (pw_pow _ _ _))

theorem lift_residue (k e a : PTm n) (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] rem (pw a (liftExponent q k e)) q ≐ rem (pw a e) q :=
  (rem_of_eq (pw_pow _ _ _).eqSymm).eqTrans
    (rem_pow_congr (prime_eq_succ_pred hq) (teichmuller_residue q k a hq) e)

theorem lift_mul (q k e j : PTm n) :
    Γ ⊢[PRAAx] j * liftExponent q k e ≐ liftExponent q k (j*e) := by
  unfold liftExponent
  ipra_ring

#print axioms subst_liftExponent
#print axioms lift_positive
#print axioms lift_congr
#print axioms lift_residue
#print axioms lift_mul

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
