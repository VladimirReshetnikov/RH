import IPRADerivations.Algebra.FiniteSeries.RationalUniformPrefix
import IPRADerivations.Analysis.Polynomials.Products.RationalTupleProduct
import IPRADerivations.Foundations.BoundedInductTactic

/-! # Powers under a uniform clearing exponent

The rational fold keeps a fixed prefix at every stage. If the input
requires exponent a, the j-th power requires exponent j*a. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_decode)
open LeanProofs.IPRA.Analysis
open RationalTupleProduct (unit unit_at subst_unit fold subst_fold)
open RationalPolynomialBuffersGaussianEmbedding (padded_outside)
open RationalPolynomialProductGaussianEmbedding (subst_product)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem uniform_unit (p k F R S X N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    Γ ⊢[PRAAx] uniformPrefix p k F R S X zero N (unit N) (jetUnit (pw p k) F R S N) := by
  unfold uniformPrefix
  ipra_enter [hi] with [hp,hq,hF,hR] using
    [subst_prime,subst_scaledEntry,subst_entry,subst_jetUnit,subst_unit]
  ipra_scope i sh Δ shifting [p,k,F,R,S,X,N]
  refine scaled_entry_congr (unit_at _ _ (le_of_lt hi)) (.eqRefl _) ?_
  ipra_cases (zero_or_succ i) as [z,s] with [hp,hq,hF,hR,hi]
  · have h := scaled_singleton_at p' k' F' R' S' X' N' i hp hq hF hR hi
    ipra_rw [z.eqSymm] using [subst_scaledEntry]
    exact h
  · refine scaled_entry_congr (b := coeffZero (pw p' k') F') (padded_outside _ _ _ (le_congr (.eqRefl _) s.eqSymm
      (Common.one_le_succ _))) ((sequence_decode constantBody hi).eqTrans ?_) ?_
    · ipra_rw [s] using [subst_inst2]
      exact constant_succ _ _ _ _
    have e := scaled_rational_zero p' k' F' R' S' X' zero hp
    exact .andI e.andE₁ e.andE₂.eqSymm

theorem uniform_power (p k F R S X A B a N j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (ha : Γ ⊢[PRAAx] uniformPrefix p k F R S X a N A B) :
    Γ ⊢[PRAAx] uniformPrefix p k F R S X (j*a) N (fold (var 1) N j A)
      (jetPower (pw p k) F R S N B j) := by
  ipra_binduct_upto j using [subst_uniformPrefix,subst_fold,subst_jetPower]
  · ipra_rw [zero_mul,RationalTupleProduct.fold_zero,jet_power_zero] using [subst_uniformPrefix]
    exact uniform_unit _ _ _ _ _ _ _ hp hq hF hR
  · ipra_step [ih,hi] with [hp,hq,hF,hR,ha] using
      [subst_prime,subst_uniformPrefix,subst_fold,subst_jetPower]
    ipra_rw [succ_mul,RationalTupleProduct.fold_succ,jet_power_succ] using [subst_uniformPrefix]
    exact uniform_product _ _ _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR ih ha

#print axioms uniform_unit
#print axioms uniform_power

end LeanProofs.IPRA.Algebra.FiniteSeries
