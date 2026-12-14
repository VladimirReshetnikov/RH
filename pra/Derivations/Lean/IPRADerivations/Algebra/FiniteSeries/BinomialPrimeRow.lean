import IPRADerivations.Algebra.FiniteSeries.BinomialComm
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Fermat

/-! # Splitting the prime row of a binomial convolution

If the first series has zero constant coefficient, only the last
endpoint survives modulo p. The quotient of the other terms is
computed before reduction in the coefficient ring. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (prime_dvd_binom subst_prime)
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_self')

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private def primeCross (h : PTm 2) : PTm 2 :=
  let a := fstT (fstT (var 1))
  let p := sndT (sndT (var 1))
  coeffScale (fstT a) (sndT a) (quo (binom p (var 0)) p) h

private theorem prime_cross_weight (h : PTm 2) (q F R S A B p i : PTm n) :
    Γ ⊢[PRAAx] inst2 (primeCross h) i (crossData q F R S A B p) ≐
      coeffScale q F (quo (binom p i) p) (inst2 h i (crossData q F R S A B p)) := by
  ipra_eval [primeCross,crossData,subst_coeffScale,quo,binom,bden,Analysis.Products.fact]

private theorem prime_cross_at (f g : PTm 2) (q F R S A B p i : PTm n) :
    Γ ⊢[PRAAx] inst2 (primeCross (crossBody f g)) i (crossData q F R S A B p) ≐
      coeffScale q F (quo (binom p i) p)
        (coeffMul q F R S (inst2 f i A) (inst2 g (monus p i) B)) := by
  exact (prime_cross_weight _ _ _ _ _ _ _ _ _).eqTrans
    (scalar_right_congr _ _ _ (cross_at f g q F R S A B p i))

def binomialPrimeQuotient (f g : PTm 2) (q F R S A B p : PTm n) :=
  coeffSum (primeCross (crossBody f g)) q F p (crossData q F R S A B p)
omit [Coefficients] in
ipra_subst binomialPrimeQuotient [subst_coeffSum,subst_crossData]

omit [Coefficients] in
private theorem binom_div_prime (p i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt (succ i) p) :
    Γ ⊢[PRAAx] binom p (succ i) ≐ p * quo (binom p (succ i)) p := by
  have e := Common.pos_of_two_le hp.andE₁
  have h := prime_dvd_binom hp e (Common.le_of_lt_succ (le_congr (.eqRefl _) e hi))
  exact (div_mod_at (x := binom p (succ i)) e).andE₁.eqTrans ((congrAdd (.eqRefl _) h).eqTrans (add_zero _))

theorem binomial_prime_row (f g : PTm 2) (q F R S A B p : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] inst2 f zero A ≐ coeffZero q F) :
    Γ ⊢[PRAAx] binomialConvolution f g q F R S A B p ≐
      coeffAdd q F (coeffScale q F p (binomialPrimeQuotient f g q F R S A B p))
        (coeffMul q F R S (inst2 f p A) (inst2 g zero B)) := by
  unfold binomialConvolution
  refine (coeff_sum_succ _ _ _ _ _).eqTrans (sum_congr _ _ ?_ ?_)
  · refine Prf.eqSymm (fold_scale (primeCross (crossBody f g)) (binomialCross f g) _ _ _ _ _ _ hq ?_)
    ipra_enter [hi] with [hp,hq,ha] using [subst_prime,subst_inst2,subst_coeffZero,subst_crossData]
    ipra_scope i sh Δ shifting [p]
    ipra_cases (zero_or_succ (var 0 : PTm (n+1))) as [z,s] with [hp,hq,ha,hi]
    · ipra_rw [z,prime_cross_at,binomial_cross_at,ha,empty_left_product,scalar_zero_vec,scalar_zero_vec,scalar_zero_vec]
        using [subst_inst2,subst_coeffScale,subst_coeffMul]
    · have eq := binom_div_prime p' (pred i) hp (lt_congr s (.eqRefl _) hi)
      ipra_rw [s,prime_cross_at,binomial_cross_at,scale_mul _ _ _ _ _ hq,←eq]
        using [subst_inst2,subst_coeffScale]
  · ipra_rw [binomial_cross_at,binom_self',monus_self] using [subst_coeffScale,subst_coeffMul,subst_inst2]
    exact one_product _ _ _ _ _ _ hq

#print axioms subst_binomialPrimeQuotient
#print axioms binomial_prime_row

end LeanProofs.IPRA.Algebra.FiniteSeries
