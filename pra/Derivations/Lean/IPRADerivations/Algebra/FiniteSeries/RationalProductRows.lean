import IPRADerivations.Algebra.FiniteAlgebra.RationalProductIntegral
import IPRADerivations.Algebra.FiniteAlgebra.CyclicTensor
import IPRADerivations.Algebra.FiniteSeries.RationalMatrixReduction

/-! # Applying a rational algebra element to a list of vector coefficients

The input is indexed first by monomial. The output is indexed first by
coordinate, so each row can be used directly as a scalar prefactor. -/

set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open FiniteAlgebra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Analysis
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open RationalPolynomialPrimeIntegral (coefficients subst_coefficients read)
open RationalDeterminantPrimeIntegral (subst_integral)
open private integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def productCell : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  entry (rationalProduct (fstT a) (sndT a) (fstT b) (entry (sndT b) (var 1))) (var 0)

def productRows (T m N W Y : PTm n) :=
  table productCell m N (pairT (pairT T m) (pairT W Y))
ipra_subst productRows [subst_table]

theorem product_rows_at (T m N W Y l i : PTm n) (hl : Γ ⊢[PRAAx] lt l m)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (entry (productRows T m N W Y) l) i ≐
      entry (rationalProduct T m W (entry Y i)) l := by
  refine (table_lookup productCell m N (pairT (pairT T m) (pairT W Y)) l i hl hi).eqTrans ?_
  have h := fst_pair (Γ := Γ) (pairT T m) (pairT W Y)
  have k := snd_pair (Γ := Γ) (pairT T m) (pairT W Y)
  ipra_congr (entry (rationalProduct (var 0) (var 1) (var 2) (entry (var 3) (var 4))) (var 5) : PTm 6)
    with [h.fstE,h.sndE,k.fstE,k.sndE,.eqRefl i,.eqRefl l]
    using [productCell,subst_entry,subst_rationalProduct]

theorem integral_product_rows (p T m N W Y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hw : Γ ⊢[PRAAx] coefficients p W m) (hy : Γ ⊢[PRAAx] integralRows p Y N m) :
    Γ ⊢[PRAAx] integralRows p (productRows T m N W Y) m N := by
  unfold integralRows coefficients
  ipra_enter [hl,hi] with [hp,hw,hy] using [subst_prime,subst_coefficients,subst_integralRows,
    subst_integral,subst_entry,subst_productRows]
  ipra_specialize hy at (var 0) as h with [hi] using [integralRows,subst_coefficients,subst_entry]
  exact integral_congr _ (product_rows_at _ _ _ _ _ _ _ hl hi)
    (read _ _ _ _ (integral_rational_product _ _ _ _ _ hp hw h) hl)

/-- Multiply every coefficient by X^k in the cyclic algebra, for k < m. -/
def phaseRows (m N k Y : PTm n) := productRows (cyclicTensor m) m N (rationalBasis m k) Y
ipra_subst phaseRows [subst_productRows,subst_cyclicTensor,subst_rationalBasis]

theorem integral_phase_rows (p m N k Y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hy : Γ ⊢[PRAAx] integralRows p Y N m) :
    Γ ⊢[PRAAx] integralRows p (phaseRows m N k Y) m N :=
  integral_product_rows _ _ _ _ _ _ hp (integral_rational_basis _ _ _ hp) hy

#print axioms product_rows_at
#print axioms integral_product_rows
#print axioms integral_phase_rows

end LeanProofs.IPRA.Algebra.FiniteSeries
