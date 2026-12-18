import IPRADerivations.Analysis.Polynomials.Horner.MultivariateMatrices.Translation.Rows
import IPRADerivations.Analysis.Polynomials.Horner.MultivariateMatrices.Commutation
import IPRADerivations.Analysis.Polynomials.Horner.MultivariateMatrices.Integral

/-! # Degree, integrality and commutation after one translation -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate.Translation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (not_dvd_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianRationalSyntheticBounds (natCode)
open RationalCyclicAction (subst_commutes commute_scale flip)
open RationalDeterminantPrimeIntegral (integral)
open RationalIntegerNormalization (normalize_unit_denominator)
open RationalLocalInversion (integralRect_scaleMat)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p P m s d N k i j W : PTm n}

private theorem scale_integral (b : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] RationalDeterminantPrimeIntegral.integral p (natCode b) := by
  have e := normalize_unit_denominator (Γ := Γ) (ZT.ofNat b)
  exact .impI (.impE (not_dvd_one hp.andE₁).wk (dvd_congr e.wk Prf.hyp0))

theorem replace_bounded (k : PTm n) (a : Γ ⊢[PRAAx] bounded P s d N)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] boundedRow (replace (exponents P i) s k j) s N := by
  unfold boundedRow
  ipra_enter [hl] with [a,hi,hj] using [subst_bounded,subst_entry,subst_replace,subst_exponents]
  ipra_scope l sh _
  ipra_cases eq_or_ne l (sh k) as [yes,no] with [a,hi,hj,hl]
  · have h := lt_congr yes (.eqRefl _) hl
    ipra_rw [yes,replace_hit _ _ h] using [subst_entry]
    exact hj
  · ipra_rw [replace_miss _ _ hl no]
    exact bounded_at a hi hl

theorem translate_bounded (m k : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (a : Γ ⊢[PRAAx] bounded P s d N) :
    Γ ⊢[PRAAx] bounded (translate m P s d N k) s (N*d) N := by
  unfold bounded
  ipra_enter [hl] with [hN,a] using [subst_bounded,subst_boundedRow,subst_exponents,subst_translate]
  ipra_scope l sh _
  have w := Common.pos_of_one_le hN
  have e := projections (decode (sh m) (sh P) (sh s) (sh k) hl)
  ipra_rw [e.andE₂] using [subst_boundedRow]
  exact replace_bounded _ a (Division.quo_lt_of_lt_mul w hl) (div_mod_at (x := l) w).andE₂

theorem translate_integral (s k : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hN : Γ ⊢[PRAAx] le one N)
    (a : Γ ⊢[PRAAx] integralPolynomial p m P d) :
    Γ ⊢[PRAAx] integralPolynomial p m (translate m P s d N k) (N*d) := by
  unfold integralPolynomial
  ipra_enter [hl] with [hp,hN,a] using [subst_prime,subst_integralPolynomial,subst_integralRect,
    subst_coefficient,subst_translate]
  ipra_scope l sh _
  have e := projections (decode (sh m) (sh P) (sh s) (sh k) hl)
  ipra_rw [e.andE₁] using [subst_integralRect]
  exact integralRect_scaleMat _ _ _ _ _ hp (scale_integral _ hp)
    (coefficient_integral a (Division.quo_lt_of_lt_mul (Common.pos_of_one_le hN) hl))

theorem translate_central (s k : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (a : Γ ⊢[PRAAx] centralPolynomial m P d W) :
    Γ ⊢[PRAAx] centralPolynomial m (translate m P s d N k) (N*d) W := by
  unfold centralPolynomial
  ipra_enter [hl] with [hN,a] using [subst_centralPolynomial,subst_commutes,subst_coefficient,
    subst_translate]
  ipra_scope l sh _
  have e := projections (decode (sh m) (sh P) (sh s) (sh k) hl)
  ipra_rw [e.andE₁] using [subst_commutes]
  exact flip (commute_scale _ (flip (coefficient_commutes a
    (Division.quo_lt_of_lt_mul (Common.pos_of_one_le hN) hl))))

#print axioms replace_bounded
#print axioms translate_bounded
#print axioms translate_integral
#print axioms translate_central

end LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate.Translation
