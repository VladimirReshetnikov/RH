import IPRADerivations.AnalyticNumberTheory.GRH.Completion.EffectiveIndexScan
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.SourceIndexEffectiveProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.PrimeReading

/-!
# The source index product is positive at a positive level

For arbitrary terms in an arbitrary context that derives `1 ≤ N`:

* `one_le_factor`: every factor of the scan is at least one;
* `one_le_scan`, `one_le_index_product`, `one_le_effective_product`: so are the scan at every
  length, the source index product and the effective index product.

The only position with base zero is `p = 0`. It is not the level, and it fails the prime test of
the support (`prime_of_test`), so its factor is `0 ^ 0 = 1`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.EffectiveIndexPositive

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open SourceIndexArithmetic (factor)
open SourceIndexProduct (exponent scanProduct scan_product_succ indexProduct)
open SourceIndexEffectiveProduct (effectiveProduct)
open EffectiveIndexSupport

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The off-level test fails at position zero, which is not prime. -/
theorem exceptional_zero_at_zero {p : PTm k} (cutoff d q m : PTm k) (hp : Γ ⊢[PRAAx] p ≐ zero) :
    Γ ⊢[PRAAx] exceptional p cutoff d q m ≐ zero :=
  mul_eq_zero_of_left (mul_eq_zero_of_left (mul_eq_zero_of_left (mul_eq_zero_of_left
    (mul_eq_zero_of_left (mul_eq_zero_of_left
      (eqb_of_ne (.impI (not_succ_le_self one _
        (le_trans (le_congr (.eqRefl _) hp.wk
          (prime_of_test (le_congr (.eqRefl _) Prf.hyp0.eqSymm (le_refl one))).andE₁)
          (zero_le one))))))))))

private theorem one_le_of_eq_one {a : PTm k} (h : Γ ⊢[PRAAx] a ≐ one) : Γ ⊢[PRAAx] le one a :=
  le_congr (.eqRefl _) h.eqSymm (le_refl one)

/-- At a positive level every factor of the scan is at least one. -/
theorem one_le_factor {N : PTm k} (p cutoff d q m U E : PTm k) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le one (factor p N cutoff d q m (exponent p N U E)) :=
  .orE (Common.eqb_zero_or_one p N)
    (let read := factor_off_level (Γ := (eqb p N ≐ zero) :: Γ) cutoff d q m U E Prf.hyp0
     .orE (zero_or_succ p)
      (one_le_of_eq_one (read.wk.eqTrans
        ((congrPw (.eqRefl p) (mul_eq_zero_of_left (exceptional_zero_at_zero cutoff d q m Prf.hyp0))).eqTrans
          (pw_zero p))))
      (le_congr (.eqRefl _) read.wk.eqSymm (pw_one_le (Common.one_le_of_pos Prf.hyp0) _)))
    (le_congr (.eqRefl _) (factor_at_level cutoff d q m U E Prf.hyp0).eqSymm (pw_one_le hN.wk _))

/-- At a positive level the scan is at least one at every length. -/
theorem one_le_scan {N : PTm k} (X d q m U E len : PTm k) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le one (scanProduct N X d q m U E len) := by
  ipra_qfind_at len with (le one (scanProduct (Syn.shift N) (Syn.shift X) (Syn.shift d)
    (Syn.shift q) (Syn.shift m) (Syn.shift U) (Syn.shift E) (var 0))) (le_QF _ _)
    [subst_scanProduct]
  · exact one_le_of_eq_one (scan_zero N X d q m U E)
  · exact le_congr (.eqRefl _) (scan_product_succ _ _ _ _ _ _ _ _).eqSymm
      (Common.one_le_mul _ _ Prf.hyp0 (one_le_factor _ _ _ _ _ _ _ (Order.shift_one_le hN).wk))

/-- At a positive level the source index product is at least one. -/
theorem one_le_index_product {N : PTm k} (X d q m U E : PTm k) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le one (indexProduct N X d q m U E) :=
  one_le_scan X d q m U E (succ N + X) hN

/-- At a positive level the effective index product is at least one. -/
theorem one_le_effective_product {N : PTm k} (X d q m f a b dim : PTm k) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le one (effectiveProduct N X d q m f a b dim) :=
  one_le_index_product X d q m _ _ hN

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.EffectiveIndexPositive
