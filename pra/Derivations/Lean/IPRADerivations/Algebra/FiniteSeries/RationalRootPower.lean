import IPRADerivations.Algebra.FiniteSeries.RationalRootWindow
import IPRADerivations.Foundations.BoundedInductTactic

/-! # Transporting arbitrary rational polynomial powers

At exponent j the rational product program stores j M + 1 coefficients.
Compare with a fixed modular length N throughout, extending the shorter
polynomial by zero. The exponent is a term of iPRA. -/

set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Analysis.RationalPolynomialBuffersGaussianEmbedding (padded_inside subst_padded)
open LeanProofs.IPRA.Analysis.RationalPolynomialPowers (powerPrefix power subst_powerPrefix prefix_zero prefix_succ)
open LeanProofs.IPRA.Analysis.RationalPolynomialProductGaussianEmbedding (subst_product)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private theorem scaled_power_step (p k F R S X N M A B K j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (ha : Γ ⊢[PRAAx] scaledPrefix p k F R S X N A B)
    (hn : Γ ⊢[PRAAx] le N (succ M)) (hj : Γ ⊢[PRAAx] lt j K)
    (ih : Γ ⊢[PRAAx] scaledWindow p k F R S X N (j*M)
      (powerPrefix A M K j) (jetPower (pw p k) F R S N B j)) :
    Γ ⊢[PRAAx] scaledWindow p k F R S X N (succ j*M)
      (powerPrefix A M K (succ j)) (jetPower (pw p k) F R S N B (succ j)) := by
  ipra_rw [prefix_succ _ _ _ _ hj,jet_power_succ,succ_mul] using [subst_scaledWindow,subst_product]
  unfold scaledWindow
  ipra_enter [hi] with [hp,hq,hF,hR,ha,hn,ih] using
    [subst_prime,subst_scaledEntry,subst_scaledWindow,subst_scaledPrefix,subst_padded,subst_product,
      subst_entry,subst_powerPrefix,subst_jetMul,subst_jetPower]
  ipra_scope i sh Δ shifting [M,j]
  have hr := Common.le_of_lt_succ (le_trans hi hn)
  have inside := Common.lt_succ_of_le (le_trans hr (le_add_left M' (j'*M')))
  refine scaled_entry_congr (padded_inside _ _ _ inside) (.eqRefl _) ?_
  exact scaled_window_product _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR ih ha hi hr

theorem scaled_power_window (p k F R S X N M A B K j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (ha : Γ ⊢[PRAAx] scaledPrefix p k F R S X N A B)
    (hn : Γ ⊢[PRAAx] le N (succ M)) (hj : Γ ⊢[PRAAx] le j K) :
    Γ ⊢[PRAAx] scaledWindow p k F R S X N (j*M)
      (powerPrefix A M K j) (jetPower (pw p k) F R S N B j) := by
  ipra_binduct_upto j using [subst_scaledWindow,subst_powerPrefix,subst_jetPower]
  · ipra_rw [zero_mul,prefix_zero,jet_power_zero] using [subst_scaledWindow]
    unfold scaledWindow
    ipra_enter [hi] with [hp,hq,hF,hR] using
      [subst_prime,subst_scaledEntry,subst_padded,subst_entry,subst_jetUnit]
    exact scaled_singleton_at _ _ _ _ _ _ _ _ hp hq hF hR hi
  · ipra_step [ih,hi] with [hp,hq,hF,hR,ha,hn,hj] using
      [subst_prime,subst_scaledWindow,subst_scaledPrefix,subst_powerPrefix,subst_jetPower]
    exact scaled_power_step _ _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR ha hn (le_trans hi hj) ih

theorem scaled_prefix_power (p k F R S X N M A B K : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (ha : Γ ⊢[PRAAx] scaledPrefix p k F R S X N A B)
    (hn : Γ ⊢[PRAAx] le N (succ M)) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] scaledPrefix p k F R S X N (power A M K) (jetPower (pw p k) F R S N B K) := by
  have bound := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right M hk)
  exact scaled_window_prefix (scaled_power_window _ _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR ha hn (le_refl K))
    (le_trans hn (Common.succ_le_succ bound))

#print axioms scaled_power_window
#print axioms scaled_prefix_power

end LeanProofs.IPRA.Algebra.FiniteSeries
