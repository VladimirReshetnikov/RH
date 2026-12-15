import IPRADerivations.Algebra.FiniteSeries.RationalRootPrefix
import IPRADerivations.Algebra.FiniteSeries.ScaledConvolution
import IPRADerivations.Analysis.Polynomials.Products.RationalConvolutionWindow

/-! # Comparison of rational polynomial products with modular Cauchy products

The rational inputs can have different degree bounds. Compare through a
common prefix, using only coefficients on the requested diagonal. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Analysis.RationalPolynomialProductGaussianEmbedding
  (product subst_product contribution_body_at contribution_inside product_lookup)
open LeanProofs.IPRA.Analysis.GaussianRationalPolynomialProduct (data subst_data)
open LeanProofs.IPRA.Analysis.RationalPolynomialBuffersGaussianEmbedding (padded_inside)
open LeanProofs.IPRA.Analysis.RationalEulerProduct (coefficient_clip)
open LeanProofs.IPRA.Analysis.RationalAlgebra (multiply_congr)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private theorem scaled_pair (p k F R S X A B C D N M m i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (ha : Γ ⊢[PRAAx] scaledPrefix p k F R S X N A C)
    (hb : Γ ⊢[PRAAx] scaledPrefix p k F R S X N B D)
    (hm : Γ ⊢[PRAAx] lt m N) (bound : Γ ⊢[PRAAx] le m M) (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    Γ ⊢[PRAAx] scaledEntry p k F R S X m
      (inst2 Analysis.RationalPolynomialProductGaussianEmbedding.contributionBody i (data A B M m))
      (inst2 (crossBody jetEntry jetEntry) i (crossData (pw p k) F R S C D m)) := by
  have left := Common.le_of_lt_succ hi
  have right := Common.monus_le_self (Γ := Γ) m i
  have inside := Common.lt_succ_of_le (le_trans right bound)
  refine scaled_entry_congr ((contribution_body_at A B M m i).eqTrans
    ((contribution_inside _ _ _ _ _ left).eqTrans
      (multiply_congr (.eqRefl _) (padded_inside _ _ _ inside)))) (convolution_pair_at (pw p k) F R S C D m i) ?_
  exact scaled_entry_product hp hq hF hR (scaled_prefix_at ha (lt_of_le_of_lt left hm))
    (scaled_prefix_at hb (lt_of_le_of_lt right hm)) (eq_add_of_le left)

theorem scaled_product_at (p k F R S X A B C D N L M m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (ha : Γ ⊢[PRAAx] scaledPrefix p k F R S X N A C)
    (hb : Γ ⊢[PRAAx] scaledPrefix p k F R S X N B D)
    (hm : Γ ⊢[PRAAx] lt m N) (hl : Γ ⊢[PRAAx] le m L) (hr : Γ ⊢[PRAAx] le m M) :
    Γ ⊢[PRAAx] scaledEntry p k F R S X m (entry (product A B L M) m)
      (entry (jetMul (pw p k) F R S N C D) m) := by
  refine scaled_entry_congr ((product_lookup A B L M m (le_trans hl (le_add_right L M))).eqTrans
    (coefficient_clip A B M m (succ L) (Common.succ_le_succ hl))) (jet_mul_at (pw p k) F R S N C D m hm) ?_
  refine scaled_rational_sum Analysis.RationalPolynomialProductGaussianEmbedding.contributionBody
    (crossBody jetEntry jetEntry) p k F R S X m (succ m) (data A B M m) (crossData (pw p k) F R S C D m) hp ?_
  ipra_enter [hi] with [hp,hq,hF,hR,ha,hb,hm,hr] using
    [subst_prime,subst_scaledPrefix,subst_scaledEntry,subst_data,subst_crossData]
  exact scaled_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR ha hb hm hr hi

theorem scaled_prefix_product (p k F R S X A B C D N L M : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (ha : Γ ⊢[PRAAx] scaledPrefix p k F R S X N A C)
    (hb : Γ ⊢[PRAAx] scaledPrefix p k F R S X N B D)
    (hl : Γ ⊢[PRAAx] le N (succ L)) (hr : Γ ⊢[PRAAx] le N (succ M)) :
    Γ ⊢[PRAAx] scaledPrefix p k F R S X N (product A B L M) (jetMul (pw p k) F R S N C D) := by
  unfold scaledPrefix
  ipra_enter [hm] with [hp,hq,hF,hR,ha,hb,hl,hr] using
    [subst_prime,subst_scaledPrefix,subst_scaledEntry,subst_product,subst_jetMul,subst_entry]
  exact scaled_product_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR ha hb hm
    (Common.le_of_lt_succ (le_trans hm hl)) (Common.le_of_lt_succ (le_trans hm hr))

#print axioms scaled_product_at
#print axioms scaled_prefix_product

end LeanProofs.IPRA.Algebra.FiniteSeries
