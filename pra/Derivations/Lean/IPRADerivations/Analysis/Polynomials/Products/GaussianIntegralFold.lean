import IPRADerivations.Core.Chain
import IPRADerivations.Analysis.Polynomials.Products.GaussianIntegralProduct
import IPRADerivations.Analysis.Polynomials.Products.GaussianPolynomialProductFold

/-! # Integer coefficients under scaling and finite products -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.GaussianIntegralProduct

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr length subst_length)
open GaussianPolynomialProductFold (fold subst_fold fold_zero fold_succ)
open GaussianRationalCoefficientScaling (scaled subst_scaled scaled_lookup)
open GaussianRationalLowCoefficientConvolution (exponent_inside)
open GaussianRationalMonicReduction (constant subst_constant singleton singleton_lookup singleton_length)
open GaussianRationalPolynomialBuffers (pad_tail)
open SourceCoefficientReductionIntegerReading (integral subst_integral integral_one integral_congr integral_mul)
open SourceCoefficientReductionIntegralCoefficients (prefixIntegral subst_prefixIntegral prefix_integral_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {s A d : PTm n}

theorem constant_integral (hs : Γ ⊢[PRAAx] integral s) :
    Γ ⊢[PRAAx] prefixIntegral (constant s one) zero := by
  unfold prefixIntegral
  ipra_enter [hi] with [hs] using [subst_constant,subst_integral,one]
  ipra_scope i sh Δ shifting [s]
  refine integral_congr (Prf.eqTrans (exponent_inside _ _ _ (Order.le_of_lt_succ hi)) ?_).eqSymm hs
  have pos : Δ ⊢[PRAAx] lt zero (length (singleton s')) :=
    le_congr (.eqRefl _) (singleton_length _).eqSymm (le_refl _)
  exact ipra_chain [entry_congr (.eqRefl _) (Prf.eqTrans (zero_monus _)
    ((congrAdd (pred_succ zero) (.eqRefl zero)).eqTrans (add_zero _)).eqSymm),
    pad_tail _ _ _ pos,singleton_lookup _]

theorem scaled_integral (hs : Γ ⊢[PRAAx] integral s) (len : Γ ⊢[PRAAx] length A ≐ succ d)
    (h : Γ ⊢[PRAAx] prefixIntegral A d) :
    Γ ⊢[PRAAx] prefixIntegral (scaled A s) d := by
  unfold prefixIntegral
  ipra_enter [hi] with [hs,len,h] using [subst_scaled,subst_integral,subst_length,subst_prefixIntegral]
  have he := Order.le_of_lt_succ hi
  have lt := lt_congr (.eqRefl _) len.eqSymm (Order.lt_succ_of_le (Common.monus_le_self _ (var 0)))
  exact integral_congr ((exponent_inside _ _ _ he).eqTrans (scaled_lookup _ _ _ lt)).eqSymm
    (integral_mul _ _ hs (integral_congr (exponent_inside _ _ _ he) (prefix_integral_at _ _ _ h hi)))

theorem fold_integral (f t : PTm 2) (N x : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      prefixIntegral (inst2 f (var 0) (Syn.shift x)) (inst2 t (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] prefixIntegral (fold f t N x) (ap2 (sumF t) N x) := by
  ipra_binduct_upto N using [subst_prefixIntegral,subst_fold,subst_ap2]
  · ipra_rw [fold_zero,sum_zero] using [subst_prefixIntegral]
    exact constant_integral integral_one
  · ipra_step [ih,hi] using [subst_prefixIntegral,subst_fold,subst_ap2]
    ipra_rw [fold_succ,sum_succ'] using [subst_prefixIntegral]
    exact product_prefix_integral _ _ _ _ ih (h.allOpen.wk.wk.impE hi)

#print axioms constant_integral
#print axioms scaled_integral
#print axioms fold_integral

end LeanProofs.IPRA.Analysis.GaussianIntegralProduct
