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
    Γ ⊢[PRAAx] exceptional p cutoff d q m ≐ zero := by
  have notPrime : Γ ⊢[PRAAx] eqb (ap1 primeCode p) one ≐ zero := by
    refine eqb_of_ne (.impI ?_)
    have test : ((ap1 primeCode p ≐ one) :: Γ) ⊢[PRAAx] le (succ zero) (ap1 primeCode p) :=
      le_congr (.eqRefl _) Prf.hyp0.eqSymm (le_refl one)
    have isPrime := prime_of_test test
    unfold Primes.prime at isPrime
    have large : ((ap1 primeCode p ≐ one) :: Γ) ⊢[PRAAx] le two zero :=
      le_congr (.eqRefl _) hp.wk isPrime.andE₁
    exact not_succ_le_self one _ (le_trans large (zero_le one))
  unfold exceptional
  exact mul_eq_zero_of_left (mul_eq_zero_of_left (mul_eq_zero_of_left (mul_eq_zero_of_left
    (mul_eq_zero_of_left (mul_eq_zero_of_left notPrime)))))

private theorem one_le_of_eq_one {a : PTm k} (h : Γ ⊢[PRAAx] a ≐ one) : Γ ⊢[PRAAx] le one a :=
  le_congr (.eqRefl _) h.eqSymm (le_refl one)

/-- At a positive level every factor of the scan is at least one. -/
theorem one_le_factor {N : PTm k} (p cutoff d q m U E : PTm k) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le one (factor p N cutoff d q m (exponent p N U E)) := by
  refine .orE (Common.eqb_zero_or_one p N) ?_ ?_
  · have read := factor_off_level (Γ := (eqb p N ≐ zero) :: Γ) cutoff d q m U E Prf.hyp0
    refine .orE (zero_or_succ p) ?_ ?_
    · exact one_le_of_eq_one (read.wk.eqTrans
        ((congrPw (.eqRefl p) (mul_eq_zero_of_left (exceptional_zero_at_zero cutoff d q m Prf.hyp0))).eqTrans
          (pw_zero p)))
    · exact le_congr (.eqRefl _) read.wk.eqSymm (pw_one_le (Common.one_le_of_pos Prf.hyp0) _)
  · exact le_congr (.eqRefl _) (factor_at_level cutoff d q m U E Prf.hyp0).eqSymm (pw_one_le hN.wk _)

/-- At a positive level the scan is at least one at every length. -/
theorem one_le_scan {N : PTm k} (X d q m U E len : PTm k) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le one (scanProduct N X d q m U E len) := by
  let φ : Fm PTm (k + 1) := le one (scanProduct (Syn.shift N) (Syn.shift X) (Syn.shift d) (Syn.shift q)
    (Syn.shift m) (Syn.shift U) (Syn.shift E) (var 0))
  have all : Γ ⊢[PRAAx] Fm.all φ := by
    refine PRA.qfInd φ (le_QF _ _) ?_ ?_
    · simp only [φ, subst_le, subst_scanProduct, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
      exact one_le_of_eq_one (scan_zero N X d q m U E)
    · simp only [φ, subst_le, subst_scanProduct, Syn.subst_var, Syn.repl_zero, subst_repl_shift,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
      have level : (φ :: Γ.map Fm.shift) ⊢[PRAAx] le one (Syn.shift N) := (Order.shift_one_le hN).wk
      exact le_congr (.eqRefl _) (scan_product_succ _ _ _ _ _ _ _ _).eqSymm
        (Common.one_le_mul _ _ Prf.hyp0 (one_le_factor _ _ _ _ _ _ _ level))
  simpa only [φ, subst_le, subst_scanProduct, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using all.allE len

/-- At a positive level the source index product is at least one. -/
theorem one_le_index_product {N : PTm k} (X d q m U E : PTm k) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le one (indexProduct N X d q m U E) :=
  one_le_scan X d q m U E (succ N + X) hN

/-- At a positive level the effective index product is at least one. -/
theorem one_le_effective_product {N : PTm k} (X d q m f a b dim : PTm k) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le one (effectiveProduct N X d q m f a b dim) :=
  one_le_index_product X d q m _ _ hN

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.EffectiveIndexPositive
