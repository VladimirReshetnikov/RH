import IPRADerivations.Algebra.FiniteAlgebra.RationalProducts
import IPRADerivations.Algebra.FiniteAlgebra.RationalLinear
import IPRADerivations.Analysis.Polynomials.Products.Powers.RationalPolynomialPrimeIntegral

/-! # Prime-integral vectors in a rational multiplication table

Natural structure constants suffice. Associativity and the existence
of a unit are unnecessary for closure under one product. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Analysis
open RationalPrimeDivisibility (nat_integral)
open RationalPolynomialPrimeIntegral (coefficients read subst_coefficients)
open RationalDeterminantPrimeIntegral (integral integral_multiply integral_sum integralTerms subst_integral)
open RationalFiniteFubini (row row_sum_at)
open private rationalBody term_at from IPRADerivations.Algebra.FiniteAlgebra.RationalProducts
open private data from IPRADerivations.Algebra.FiniteAlgebra.ResidueProducts
open private integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem integral_rational_basis (p m i : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] coefficients p (rationalBasis m i) m := by
  unfold coefficients
  ipra_enter [hl] with [hp] using [subst_prime,subst_integral,subst_entry,subst_rationalBasis]
  exact integral_congr _ (rational_basis_at _ _ _ hl) (nat_integral _ _ hp)

private theorem integral_product_row (p T m X Y i l : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] coefficients p X m) (hy : Γ ⊢[PRAAx] coefficients p Y m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] integral p (row rationalBody i m (data T X Y l)) := by
  refine integral_sum _ _ _ _ hp ?_
  unfold integralTerms
  ipra_enter [hj] with [hp,hx,hy,hi] using [subst_prime,subst_coefficients,data,
    subst_integral,subst_inst2,subst_pairT]
  exact integral_congr _ (term_at _ _ _ _ (var 0) _)
    (integral_multiply _ _ _ hp (integral_multiply _ _ _ hp
      (read _ _ _ _ hx hi) (read _ _ _ _ hy hj)) (nat_integral _ _ hp))

theorem integral_rational_coordinate (p T m X Y l : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] coefficients p X m) (hy : Γ ⊢[PRAAx] coefficients p Y m) :
    Γ ⊢[PRAAx] integral p (rationalCoordinate T m X Y l) := by
  refine integral_sum _ _ _ _ hp ?_
  unfold integralTerms
  ipra_enter [hi] with [hp,hx,hy] using [subst_prime,subst_coefficients,data,
    subst_integral,subst_inst2,subst_pairT]
  exact integral_congr _ (row_sum_at _ _ _ _)
    (integral_product_row _ _ _ _ _ _ _ hp hx hy hi)

theorem integral_rational_product (p T m X Y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] coefficients p X m) (hy : Γ ⊢[PRAAx] coefficients p Y m) :
    Γ ⊢[PRAAx] coefficients p (rationalProduct T m X Y) m := by
  unfold coefficients
  ipra_enter [hl] with [hp,hx,hy] using [subst_prime,subst_coefficients,subst_integral,subst_entry,
    subst_rationalProduct]
  exact integral_congr _ (rational_product_at _ _ _ _ _ hl)
    (integral_rational_coordinate _ _ _ _ _ _ hp hx hy)

#print axioms integral_rational_basis
#print axioms integral_rational_coordinate
#print axioms integral_rational_product

end LeanProofs.IPRA.Algebra.FiniteAlgebra
