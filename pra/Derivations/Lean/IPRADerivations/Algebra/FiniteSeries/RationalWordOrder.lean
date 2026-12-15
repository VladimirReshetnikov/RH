import IPRADerivations.Algebra.FiniteSeries.RationalRootWordRead
import IPRADerivations.Algebra.FiniteSeries.RationalWordTable
import IPRADerivations.Algebra.FiniteSeries.CharacterTable
import IPRADerivations.Analysis.Polynomials.Products.Powers.RationalPolynomialOrder
import IPRADerivations.Analysis.Polynomials.Products.Powers.RationalPolynomialPrimeIntegral

/-! # Vanishing at a word below the order of a product

The order is measured in the packed index. In particular an all-zero
prefactor kills every in-range word of every power, independently of
the second table. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Analysis
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalPolynomialOrder
open RationalPolynomialPrimeIntegral (coefficients zero_integral)
open RationalDeterminantPrimeIntegral (subst_integral)
open private integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_power_read_below (d L A B r e t u v : PTm n)
    (w : Γ ⊢[PRAAx] word d L e t) (ht : Γ ⊢[PRAAx] le t d) :
    let N := wordLength d L
    (Γ ⊢[PRAAx] starts A (succ N) u) →
    (Γ ⊢[PRAAx] starts B (succ N) v) →
    (Γ ⊢[PRAAx] lt (wordIndex d L e t) (u+r*v)) →
    (Γ ⊢[PRAAx] wordPowerRead d L A B r e t ≐ scalarZero) := by
  intro N ha hb low
  have h := product_starts _ _ _ _ _ _ ha (power_starts B N v r hb)
  exact starts_at _ _ _ _ h (le_trans (word_index_lt _ _ _ _ w ht)
    (le_trans (le_add_right N (r*N)) (by ipra_le!))) low

theorem zero_weights_integral (p N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] coefficients p (constantWeights N scalarZero) N := by
  unfold coefficients
  ipra_enter [hi] with [hp] using [subst_constantWeights,subst_scalarZero,subst_integral,
    LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_prime]
  exact integral_congr _ (constant_weight_at _ _ _ hi) (zero_integral _ hp)

theorem rational_word_zero_order (d L : PTm n) :
    let N := wordLength d L
    let A := constantWeights (wordBlock d L) scalarZero
    Γ ⊢[PRAAx] starts (rationalWordTable d L A) (succ N) N := by
  unfold starts
  ipra_enter [_hi,hu] using [subst_entry,subst_scalarZero,subst_rationalWordTable,
    subst_constantWeights,subst_wordLength,subst_wordBlock]
  ipra_scope i sh Δ shifting [d,L]
  refine (rational_word_at _ _ _ _ hu).eqTrans ?_
  ipra_cases (Common.eqb_zero_or_one (inst2 wordMask i (pairT d' L')) zero) as [off,on]
  · exact RationalArithmetic.select_zero _ _ _ off
  · exact (RationalArithmetic.select_one _ _ _ on).eqTrans
      (constant_weight_at _ _ _ (div_mod_at (word_block_pos d' L')).andE₂)

theorem zero_word_power_read (d L B r e t : PTm n)
    (w : Γ ⊢[PRAAx] word d L e t) (ht : Γ ⊢[PRAAx] le t d) :
    let A := constantWeights (wordBlock d L) scalarZero
    Γ ⊢[PRAAx] wordPowerRead d L (rationalWordTable d L A) B r e t ≐ scalarZero :=
  word_power_read_below _ _ _ _ _ _ _ _ zero w ht (rational_word_zero_order d L)
    (starts_zero _ _) (le_trans (word_index_lt _ _ _ _ w ht) (le_add_right _ _))

#print axioms word_power_read_below
#print axioms zero_weights_integral
#print axioms rational_word_zero_order
#print axioms zero_word_power_read

end LeanProofs.IPRA.Algebra.FiniteSeries
