import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialProductGaussianEmbedding
import IPRADerivations.Core.BinderTactics

/-!
# Rational codes with denominator one under the rational programs

A rational code `x` is called an integer here when its decoded denominator is one:
`denominatorOf x ≐ 1`. The rational programs of the tree normalize their results, so the sum, the
product and the negative of two integers are integers. The tree proves this only locally at a
prime (`RationalDeterminantPrimeIntegral.integral p x`, the denominator of `x` is prime to `p`).
This module passes from the local statements to the global one by the least prime factor of the
denominator, as `RationalDeterminantPrimeIntegral.determinant_denominator_one` does for the
determinant.

Proved, for arbitrary terms:

* `integer_add`, `integer_multiply`, `integer_negative`, `integer_zero`, `integer_one`,
  `integer_natCode`: the closure of integers under the rational operations and the integer
  constants;
* `integerEntries C L`: the first `L` entries of the list `C` are integers; `integer_entry_at`
  reads one entry, `entries_congr` transports the predicate along an equation of list codes;
* `coefficient_integer`, `product_integer`: the coefficients of the rational convolution product
  of two integer lists are integers;
* `horner_integer`, `evaluate_integer`: the rational Horner value of an integer list at an
  integer point is an integer.

Nothing is assumed: every hypothesis of a theorem of this module is an integrality or a length
statement about its inputs.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsIntegerScalars

open_ipra
open LeanProofs.IPRA.Analysis
open RationalSupMetric (denominatorOf)
open RationalNormalForm (denominator_positive)
open RationalDeterminantPrimeIntegral (integral integral_add integral_multiply integral_negative)
open RationalGaussianEmbedding (scalarZero scalarOne)
open RationalIntegerNormalization (normalize_unit_denominator)
open RationalPolynomialBuffersGaussianEmbedding (padded padded_inside padded_outside)
open RationalPolynomialProductGaussianEmbedding (contribution contribution_inside contribution_outside
  coefficient coefficient_zero coefficient_succ product product_lookup)
open GaussianRationalSyntheticBounds (natCode)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (lpf_dvd' lpf_prime')
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (not_dvd_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### From the primes to the denominator -/

/-- Equal codes have equal denominators. -/
theorem denominator_congr {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] denominatorOf x ≐ denominatorOf y := congrSucc (congrSnd h)

/-- A code whose denominator is prime to its own least prime factor has denominator one. -/
theorem integer_of_local (x : PTm n)
    (h : ∀ p : PTm n, (lt one (denominatorOf x) :: Γ ⊢[PRAAx] prime p) →
      (lt one (denominatorOf x) :: Γ ⊢[PRAAx] integral p x)) :
    Γ ⊢[PRAAx] denominatorOf x ≐ one := by
  refine .orE (lt_or_le one (denominatorOf x)) ?_ ?_
  · have large : lt one (denominatorOf x) :: Γ ⊢[PRAAx] lt one (denominatorOf x) := Prf.hyp0
    exact .botE _ (.impE (h _ (lpf_prime' large)) (lpf_dvd' large))
  · exact le_antisymm Prf.hyp0 (denominator_positive _)

/-- A code of denominator one is integral at every prime. -/
theorem local_of_integer (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] denominatorOf x ≐ one) : Γ ⊢[PRAAx] integral p x :=
  .impI (.impE (not_dvd_one hp.andE₁).wk (dvd_congr h.wk Prf.hyp0))

/-! ### The rational operations -/

theorem integer_add (x y : PTm n) (hx : Γ ⊢[PRAAx] denominatorOf x ≐ one)
    (hy : Γ ⊢[PRAAx] denominatorOf y ≐ one) :
    Γ ⊢[PRAAx] denominatorOf (RationalArithmetic.add x y) ≐ one :=
  integer_of_local _ fun p hp =>
    integral_add p x y hp (local_of_integer p x hp hx.wk) (local_of_integer p y hp hy.wk)

theorem integer_multiply (x y : PTm n) (hx : Γ ⊢[PRAAx] denominatorOf x ≐ one)
    (hy : Γ ⊢[PRAAx] denominatorOf y ≐ one) :
    Γ ⊢[PRAAx] denominatorOf (RationalArithmetic.multiply x y) ≐ one :=
  integer_of_local _ fun p hp =>
    integral_multiply p x y hp (local_of_integer p x hp hx.wk) (local_of_integer p y hp hy.wk)

theorem integer_negative (x : PTm n) (hx : Γ ⊢[PRAAx] denominatorOf x ≐ one) :
    Γ ⊢[PRAAx] denominatorOf (RationalArithmetic.negative x) ≐ one :=
  integer_of_local _ fun p hp => integral_negative p x hp (local_of_integer p x hp hx.wk)

theorem integer_zero : Γ ⊢[PRAAx] denominatorOf (scalarZero : PTm n) ≐ one :=
  normalize_unit_denominator _

theorem integer_one : Γ ⊢[PRAAx] denominatorOf (scalarOne : PTm n) ≐ one :=
  normalize_unit_denominator _

theorem integer_natCode (a : PTm n) : Γ ⊢[PRAAx] denominatorOf (natCode a) ≐ one :=
  normalize_unit_denominator _

/-! ### Lists of integers -/

/-- The first `L` entries of the list `C` have denominator one. -/
def integerEntries (C L : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift L) ⟶ (denominatorOf (entry (Syn.shift C) (var 0)) ≐ one))

ipra_subst integerEntries [Syn.subst_shift, Syn.shift_subst, one]

theorem integer_entry_at (C L i : PTm n) (h : Γ ⊢[PRAAx] integerEntries C L)
    (hi : Γ ⊢[PRAAx] lt i L) : Γ ⊢[PRAAx] denominatorOf (entry C i) ≐ one := by
  have rule : Γ ⊢[PRAAx] lt i L ⟶ (denominatorOf (entry C i) ≐ one) := by
    simpa [integerEntries] using h.allE i
  exact .impE rule hi

theorem entries_congr {C D L K : PTm n} (hC : Γ ⊢[PRAAx] C ≐ D) (hL : Γ ⊢[PRAAx] L ≐ K)
    (h : Γ ⊢[PRAAx] integerEntries C L) : Γ ⊢[PRAAx] integerEntries D K := by
  have out := Prf.eqSubst (Γ := Γ) (integerEntries (var 0) (var 1) : Fm PTm 2)
    ![C,L] ![D,K] (fun i => by fin_cases i; exact hC; exact hL) (by simpa using h)
  simpa using out

theorem padded_integer (C L j : PTm n) (hC : Γ ⊢[PRAAx] integerEntries C L) :
    Γ ⊢[PRAAx] denominatorOf (padded C L j) ≐ one := by
  refine .orE (lt_or_le j L) ?_ ?_
  · exact (denominator_congr (padded_inside C L j Prf.hyp0)).eqTrans
      (integer_entry_at C L j hC.wk Prf.hyp0)
  · exact (denominator_congr (padded_outside C L j Prf.hyp0)).eqTrans integer_zero

/-! ### The convolution product -/

theorem contribution_integer (P Q N M k i : PTm n)
    (hP : Γ ⊢[PRAAx] integerEntries P (succ N)) (hQ : Γ ⊢[PRAAx] integerEntries Q (succ M))
    (hi : Γ ⊢[PRAAx] lt i (succ N)) :
    Γ ⊢[PRAAx] denominatorOf (contribution P Q M k i) ≐ one := by
  refine .orE (lt_or_le k i) ?_ ?_
  · exact (denominator_congr (contribution_outside P Q M k i Prf.hyp0)).eqTrans integer_zero
  · exact (denominator_congr (contribution_inside P Q M k i Prf.hyp0)).eqTrans
      (integer_multiply _ _ (integer_entry_at P (succ N) i hP.wk hi.wk)
        (padded_integer Q (succ M) (monus k i) hQ.wk))

/-- Every partial sum of a coefficient of the convolution of two integer lists is an integer. -/
theorem coefficient_integer (P Q N M t k : PTm n)
    (hP : Γ ⊢[PRAAx] integerEntries P (succ N)) (hQ : Γ ⊢[PRAAx] integerEntries Q (succ M))
    (ht : Γ ⊢[PRAAx] le t (succ N)) :
    Γ ⊢[PRAAx] denominatorOf (coefficient P Q M t k) ≐ one := by
  ipra_qfind_upto t with (denominatorOf (coefficient (Syn.shift P) (Syn.shift Q) (Syn.shift M)
    (var 0) (Syn.shift k)) ≐ one)
  · exact (denominator_congr (coefficient_zero P Q M k)).eqTrans integer_zero
  · ipra_step [ih, hlt] with [hP, hQ, ht]
    exact (denominator_congr (coefficient_succ _ _ _ _ _)).eqTrans
      (integer_add _ _ ih (contribution_integer _ _ (Syn.shift N) _ _ _ hP hQ (le_trans hlt ht)))

/-- The coefficients of the product of two integer lists are integers. -/
theorem product_integer (P Q N M k : PTm n)
    (hP : Γ ⊢[PRAAx] integerEntries P (succ N)) (hQ : Γ ⊢[PRAAx] integerEntries Q (succ M))
    (hk : Γ ⊢[PRAAx] le k (N+M)) :
    Γ ⊢[PRAAx] denominatorOf (entry (product P Q N M) k) ≐ one :=
  (denominator_congr (product_lookup P Q N M k hk)).eqTrans
    (coefficient_integer P Q N M (succ N) k hP hQ (le_refl _))

/-! ### Horner evaluation -/

theorem horner_integer (C z L j : PTm n) (hC : Γ ⊢[PRAAx] integerEntries C L)
    (hz : Γ ⊢[PRAAx] denominatorOf z ≐ one) (hj : Γ ⊢[PRAAx] le j L) :
    Γ ⊢[PRAAx] denominatorOf (RationalPolynomialGaussianEmbedding.horner C z j) ≐ one := by
  ipra_qfind_upto j with (denominatorOf (RationalPolynomialGaussianEmbedding.horner (Syn.shift C)
    (Syn.shift z) (var 0)) ≐ one)
  · exact (denominator_congr (RationalPolynomialGaussianEmbedding.horner_zero C z)).eqTrans
      integer_zero
  · ipra_step [ih, hlt] with [hC, hz, hj]
    exact (denominator_congr (RationalPolynomialGaussianEmbedding.horner_succ _ _ _)).eqTrans
      (integer_add _ _ (integer_multiply _ _ ih hz)
        (integer_entry_at _ _ _ hC (le_trans hlt hj)))

/-- The rational value of an integer list at an integer point is an integer. -/
theorem evaluate_integer (C z L : PTm n) (hL : Γ ⊢[PRAAx] length C ≐ L)
    (hC : Γ ⊢[PRAAx] integerEntries C L) (hz : Γ ⊢[PRAAx] denominatorOf z ≐ one) :
    Γ ⊢[PRAAx] denominatorOf (RationalPolynomialGaussianEmbedding.evaluate C z) ≐ one :=
  horner_integer C z L (length C) hC hz (le_congr (.eqRefl _) hL (le_refl _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsIntegerScalars
