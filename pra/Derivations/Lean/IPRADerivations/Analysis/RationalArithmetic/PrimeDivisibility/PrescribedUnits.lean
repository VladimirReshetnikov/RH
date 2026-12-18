import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.PrescribedValuations
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationExt

/-! A prescribed rational multiplier is positive by construction.
Vanishing of all its valuations forces its canonical code to be one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPrimeValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open FactorVector (subst_val)
open PrimePowerProduct (product positive subst_product)
open Primes (prime)
open RationalGaussianEmbedding (scalarOne)
open RationalIntegerNormalization (normalize_integer)
open RationalSignedInteger (normalize_one)
open Valuation (prime_of_isP)
open ValuationExt (val_ext)
open private representation from
  IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.PrescribedValuations

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem prescribed_one (f : ZT 2) (x N : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (prime (var 0) ⟶
      ZT.eq (value (var 0) (Syn.shift (prescribed f x N))) (ZT.ofNat zero))) :
    Γ ⊢[PRAAx] prescribed f x N ≐ scalarOne := by
  have same : Γ ⊢[PRAAx] product f.pos x N ≐ product f.neg x N := by
    apply val_ext (positive _ _ _) (positive _ _ _)
    ipra_enter [hp] using [subst_val,subst_product]
    ipra_scope p sh Δ
    have primeP := prime_of_isP hp
    have atP := h.allOpen.wk.impE primeP
    let a : ZT (n+1) := ⟨Valuation.val p (product f.pos (sh x) (sh N)),
      Valuation.val p (product f.neg (sh x) (sh N))⟩
    have e : Δ ⊢[PRAAx] ZT.eq a (ZT.ofNat zero) := by
      apply ZT.derive
      simp only [Syn.shift,subst_prescribed] at atP
      exact (ZT.toZ_eq (representation f (sh x) (sh N) primeP).andE₂).symm.trans (ZT.toZ_eq atP)
    exact (add_zero _).eqSymm.eqTrans (e.eqTrans (zero_add _))
  refine (normalize_integer _ (ZT.ofNat one) _ (Order.zero_lt_of_eq_succ (positive _ _ _)) ?_).eqTrans
    (normalize_one _).eqSymm
  ipra_lc natEq same

#print axioms prescribed_one

end LeanProofs.IPRA.Analysis.RationalPrimeValuation
