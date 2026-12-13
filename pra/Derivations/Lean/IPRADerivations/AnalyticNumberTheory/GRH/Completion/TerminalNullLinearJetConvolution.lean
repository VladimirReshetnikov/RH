import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearJetScalars

/-! The Cauchy product respects coefficientwise scaling, including zero padding. -/

set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient data subst_data)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPolynomialProduct (product subst_product)
open GaussianRationalPowerAlgebra (qmul_shuffle)
open GaussianRationalFiniteSum (sum_multiply multiply_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaledCoefficients (A P d c : PTm n) :=
  Fm.all (exponentCoefficient (Syn.shift A) (Syn.shift d) (var 0) ≐
    qmul (Syn.shift c) (exponentCoefficient (Syn.shift P) (Syn.shift d) (var 0)))
ipra_subst scaledCoefficients [Syn.shift_subst,Syn.subst_shift]

theorem scaled_coefficients_at (A P d c j : PTm n)
    (h : Γ ⊢[PRAAx] scaledCoefficients A P d c) :
    Γ ⊢[PRAAx] exponentCoefficient A d j ≐ qmul c (exponentCoefficient P d j) := by
  simpa only [Fm.subst_eq,subst_exponentCoefficient,subst_qmul,Syn.subst_inst_shift,
    Syn.subst_var,Syn.inst_zero] using h.allE j

theorem scaled_product_coefficient (A B P Q d e c u j : PTm n)
    (ha : Γ ⊢[PRAAx] scaledCoefficients A P d c)
    (hb : Γ ⊢[PRAAx] scaledCoefficients B Q e u) :
    Γ ⊢[PRAAx] exponentCoefficient (product A B d e) (d+e) j ≐
      qmul (qmul c u) (exponentCoefficient (product P Q d e) (d+e) j) := by
  refine (product_padded_convolution _ _ _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _) (product_padded_convolution _ _ _ _ _).eqSymm)
  refine Prf.eqTrans ?_ (sum_multiply _ _ _ _)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hi] with [ha,hb] using [subst_data,subst_pairT,subst_qmul,subst_scaledCoefficients]
  refine (padded_convolution_body_at _ _ _ _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ (multiply_body_at _ _ _ _).eqSymm
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _) (padded_convolution_body_at _ _ _ _ _ _).eqSymm)
  exact (qmul_congr (scaled_coefficients_at _ _ _ _ _ ha)
    (scaled_coefficients_at _ _ _ _ _ hb)).eqTrans (qmul_shuffle _ _ _ _)

#print axioms scaled_coefficients_at
#print axioms scaled_product_coefficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
