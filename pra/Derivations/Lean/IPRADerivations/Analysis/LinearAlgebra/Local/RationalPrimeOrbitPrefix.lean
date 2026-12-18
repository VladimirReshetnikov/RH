import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBinomialPower
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimePowerOrbit

/-! # Geometric sums modulo an arbitrary prime

Pascal's rule and p ∣ C(p,j+1) identify the consecutive terms
C(p−1,j)(−U)^j with U^j modulo p. The matrix binomial theorem
therefore gives the length-p prefix congruence uniformly in p.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime prime_dvd_binom)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (not_dvd_one)
open LeanProofs.IPRA.Combinatorics.Binomial (binom eq_of_rem_zero)
open LeanProofs.IPRA.Combinatorics.Stirling (gle_of_le)
open LeanProofs.IPRA.Combinatorics.Vandermonde (gb congrGb)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_multiply)
open RationalBinomialPower (term subst_term term_zero term_pascal partialSum subst_partialSum
  sum_one sum_succ expansion)
open RationalBlockTriangular (matNeg subst_matNeg integralRect_matNeg matAdd_congr_matEq)
open RationalCyclicAction (power subst_power power_zero power_succ power_integral
  orbitSum subst_orbitSum orbit_succ subst_difference)
open RationalDeterminantPrimeIntegral (integral)
open RationalDivision (rationalEq_of_eq)
open RationalIntegerNormalization (normalize_unit_denominator)
open RationalLocalExceptional (matMul_neg_left)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_scaleMat
  integralRect_scaleMat)
open RationalMatrixAlgebra
open RationalPascal (orbit_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A U m p q j k : PTm n}

private theorem natural_scale (t : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] integralRect p A m m) :
    Γ ⊢[PRAAx] bound p (scaleMat (natCode (p*t)) A m m) m m (ZT.ofNat one) := by
  have d := normalize_unit_denominator (Γ := Γ) (ZT.ofNat t)
  have i : Γ ⊢[PRAAx] integral p (natCode t) :=
    .impI (.impE (not_dvd_one hp.andE₁).wk (dvd_congr d.wk Prf.hyp0))
  have b := scaled_bound one hp (integralRect_scaleMat _ _ _ _ _ hp i a)
  ipra_rw [pPow_one] at b using [subst_bound,subst_scaleMat]
  exact of_equal hp (matEq_symm (matEq_trans (scaleMat_scaleMat _ _ _ _ _)
    (scaleMat_congr_matEq (rationalEq_of_eq (natCode_multiply _ _)) (matEq_refl _ _ _)))) b

theorem prime_binomial_term (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] integralRect p A m m)
    (hq : Γ ⊢[PRAAx] p ≐ succ q) (hj : Γ ⊢[PRAAx] lt j q) :
    Γ ⊢[PRAAx] bound p (term A m (succ q) (succ j)) m m (ZT.ofNat one) := by
  have h : Γ ⊢[PRAAx] le (succ j) p :=
    le_congr (.eqRefl _) hq.eqSymm (le_trans hj (le_succ_self _))
  have e : Γ ⊢[PRAAx] gb (succ q) (succ j) ≐ p * quo (binom p (succ j)) p :=
    (congrGb hq.eqSymm (.eqRefl _)).eqTrans ((congrMul (gle_of_le h) (.eqRefl _)).eqTrans
      ((one_mul _).eqTrans (eq_of_rem_zero (Common.pos_of_two_le hp.andE₁)
        (prime_dvd_binom hp hq hj))))
  unfold term
  ipra_rw [e] using [subst_bound,subst_scaleMat,subst_natCode]
  exact natural_scale _ hp (power_integral _ _ _ _ hp a)

theorem prime_term_step (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] integralRect p U m m)
    (hq : Γ ⊢[PRAAx] p ≐ succ q) (hj : Γ ⊢[PRAAx] lt j q)
    (ih : Γ ⊢[PRAAx] sameMod p (term (matNeg U m m) m q j) (power U m j) m m) :
    Γ ⊢[PRAAx] sameMod p (term (matNeg U m m) m q (succ j)) (power U m (succ j)) m m := by
  have b := prime_binomial_term hp (integralRect_matNeg _ _ _ _ hp u) hq hj
  have e := matEq_trans (term_pascal (Γ := Γ) (matNeg U m m) m q j)
    (matAdd_congr_matEq (matEq_refl _ _ _) (matMul_neg_left _ _ _ _ _))
  ipra_rw [power_succ] using [subst_sameMod]
  exact same_trans hp (of_equal hp (matEq_symm e) b) (same_left hp u ih)

theorem prime_partial_sum (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] integralRect p U m m)
    (hq : Γ ⊢[PRAAx] p ≐ succ q) (hk : Γ ⊢[PRAAx] le k q) :
    Γ ⊢[PRAAx] sameMod p (term (matNeg U m m) m q k) (power U m k) m m ⋏
      sameMod p (partialSum (matNeg U m m) m q (succ k)) (orbitSum U m (succ k)) m m := by
  ipra_binduct_upto k using [subst_term,subst_matNeg,subst_power,subst_sameMod,
    subst_partialSum,subst_orbitSum]
  · ipra_rw [power_zero] using [subst_sameMod]
    exact .andI (same_of_equal hp (term_zero _ _ _))
      (same_of_equal hp (matEq_trans (sum_one _ _ _) (matEq_symm (orbit_one _ _))))
  · ipra_step [ih,hj] with [hp,u,hq,hk] using [subst_prime,subst_integralRect,subst_term,
      subst_matNeg,subst_power,subst_sameMod,subst_partialSum,subst_orbitSum]
    have v := prime_term_step hp u hq (lt_of_lt_of_le hj hk) ih.andE₁
    refine .andI v ?_
    ipra_rw [RationalBinomialPower.sum_succ,orbit_succ] using [subst_sameMod]
    exact same_add hp ih.andE₂ v

theorem prime_prefix (m : PTm n) (hp : Γ ⊢[PRAAx] prime p) : Γ ⊢[PRAAx] prefixAt p m := by
  unfold prefixAt
  ipra_enter [u] with [hp] using [subst_prime,subst_integralRect,subst_sameMod,subst_power,
    subst_difference,subst_orbitSum]
  ipra_scope i sh Δ
  have h := Common.pos_of_two_le hp.andE₁
  have e := (prime_partial_sum hp u h (le_refl _)).andE₂
  ipra_rw [← h] at e using [subst_sameMod,subst_partialSum,subst_orbitSum]
  refine same_trans hp (reverse_difference hp e) (same_of_equal hp ?_)
  have a := expansion (Γ := Δ) (matNeg i (sh m) (sh m)) (sh m) (pred (sh p))
  ipra_rw [← h] at a using [subst_matEq,subst_partialSum]
  exact a

theorem prime_frobenius (m : PTm n) (hp : Γ ⊢[PRAAx] prime p) : Γ ⊢[PRAAx] frobeniusAt p m :=
  prefix_frobenius hp (prime_prefix m hp)

#print axioms prime_binomial_term
#print axioms prime_term_step
#print axioms prime_partial_sum
#print axioms prime_prefix
#print axioms prime_frobenius

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
