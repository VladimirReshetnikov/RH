import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetExponentialScalar
import IPRADerivations.Analysis.Polynomials.Products.Powers.RationalPolynomialPrimeIntegral

/-! Finite exponential in powers of T with T^D=p. For the normalized
input A, the original coupling is T^I A. The entry at root degree r and
polynomial degree k sums the contributions of m<H with
(p+1+I)m ≡ r mod D. Each contribution uses the actual rational
convolution of W and A^m. No convergence assumption is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential

export LeanProofs.IPRA.Analysis.RationalPolynomialPrimeIntegral
  (coefficients subst_coefficients read zero_integral padded_integral convolution_integral
   integral_product columnBit subst_columnBit column_test integral_prefix integral_power)

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)
open RationalArithmetic (multiply subst_multiply select select_zero select_one)
open RationalDeterminantPrimeIntegral (integral integral_multiply integral_sum integralTerms)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalPolynomialPowers (power subst_power)
open RationalPolynomialProductGaussianEmbedding (coefficient subst_coefficient product product_lookup)
open private integral_congr from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weightedTerm (p D I W A N k m : PTm n) :=
  multiply (scalar p D I m) (coefficient W (power A N m) (m*N) (succ N) k)
ipra_subst weightedTerm

def summand (p D I W A N k r m : PTm n) :=
  select (eqb (residue p D I m) r) scalarZero (weightedTerm p D I W A N k m)
ipra_subst summand [select]

theorem summand_at (p D I W A N k r m : PTm n)
    (hk : Γ ⊢[PRAAx] le k N) (hr : Γ ⊢[PRAAx] residue p D I m ≐ r) :
    Γ ⊢[PRAAx] summand p D I W A N k r m ≐
      multiply (scalar p D I m) (entry (product W (power A N m) N (m*N)) k) := by
  refine (select_one _ _ _ (eqb_of_eq hr)).eqTrans ?_
  unfold weightedTerm
  ipra_rw [product_lookup W (power A N m) N (m*N) k (le_trans hk (le_add_right _ _))]
    using [subst_multiply]

theorem summand_integral (p D I C W A N k r m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] scales p D I C)
    (hw : Γ ⊢[PRAAx] coefficients p W (succ N))
    (ha : Γ ⊢[PRAAx] coefficients p A (succ N)) :
    Γ ⊢[PRAAx] integral p (summand p D I W A N k r m) := by
  ipra_cases (eq_or_ne (residue p D I m) r) as [yes,no] with [hp,h,hw,ha]
  · exact integral_congr p (select_one _ _ _ (eqb_of_eq yes))
      (integral_multiply _ _ _ hp (scalar_integral _ _ _ _ _ hp h)
        (convolution_integral _ _ _ _ _ _ hp hw (integral_power _ _ _ _ hp ha)))
  · exact integral_congr p (select_zero _ _ _ (eqb_of_ne no)) (zero_integral _ hp)

private def raw : PTm 9 :=
  summand (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 0)

def summandBody : PTm 2 := Syn.subst (Matrix.vecCons (var 0) (pairVectorField 7 (var 1))) raw

def args (p D I W A N k r : PTm n) :=
  pairT p (pairT D (pairT I (pairT W (pairT A (pairT N (pairT k r))))))
ipra_subst args

theorem body_at (p D I W A N k r m : PTm n) :
    Γ ⊢[PRAAx] inst2 summandBody m (args p D I W A N k r) ≐ summand p D I W A N k r m := by
  refine (subst_pairVector_eq (k := 7) raw m ![p,D,I,W,A,N,k,r]).eqTrans ?_
  unfold raw
  rw [subst_summand]
  simp only [Syn.subst_var]
  exact .eqRefl _

def series (p D I W A N k r H : PTm n) :=
  RationalFiniteSum.sum summandBody H (args p D I W A N k r)
ipra_subst series

theorem series_step (p D I W A N k r H : PTm n) :
    Γ ⊢[PRAAx] series p D I W A N k r (succ H) ≐
      RationalArithmetic.add (series p D I W A N k r H) (summand p D I W A N k r H) :=
  (RationalFiniteSum.sum_succ _ _ _).eqTrans
    (RationalAlgebra.add_congr (.eqRefl _) (body_at _ _ _ _ _ _ _ _ _))

theorem series_integral (p D I C W A N k r H : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] scales p D I C)
    (hw : Γ ⊢[PRAAx] coefficients p W (succ N))
    (ha : Γ ⊢[PRAAx] coefficients p A (succ N)) :
    Γ ⊢[PRAAx] integral p (series p D I W A N k r H) := by
  unfold series
  refine integral_sum _ _ _ _ hp ?_
  unfold integralTerms
  ipra_enter [_hi] with [hp,h,hw,ha] using [Fermat.subst_prime,subst_scales,subst_coefficients,subst_args]
  exact integral_congr _ (body_at _ _ _ _ _ _ _ _ _)
    (summand_integral _ _ _ _ _ _ _ _ _ _ hp h hw ha)

#print axioms summand_at
#print axioms summand_integral
#print axioms body_at
#print axioms series_step
#print axioms series_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential
