import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkWeighted

/-! Weighting a retained coefficient by its decoded monomial commutes
with Cauchy multiplication. The caller may supply any representation
of the stream of products of weighted coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalLowCoefficientConvolution (data subst_data)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum sum_congr_bounded sum_multiply multiply_body_at)
open GaussianRationalPolynomialProduct (product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem weighted_product (P Q J K d U w e : PTm n) (B : PTm 2) (t : PTm n)
    (ha : Γ ⊢[PRAAx] support P J d U) (hb : Γ ⊢[PRAAx] support Q K d U)
    (h : Γ ⊢[PRAAx] lt e (cutoff d U))
    (terms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift e)) ⟶
      inst2 B (var 0) (Syn.shift t) ≐
        qmul (weighted (Syn.shift P) (Syn.shift J) (Syn.shift d) (Syn.shift U) (Syn.shift w) (var 0))
          (weighted (Syn.shift Q) (Syn.shift K) (Syn.shift d) (Syn.shift U) (Syn.shift w)
            (monus (Syn.shift e) (var 0))))) :
    Γ ⊢[PRAAx] weighted (product P Q J K) (J+K) d U w e ≐ sum B (succ e) t := by
  unfold weighted
  refine (qmul_congr (.eqRefl (weight d U w e)) (product_padded_convolution P Q J K e)).eqTrans ?_
  refine (sum_multiply paddedConvolutionBody (weight d U w e) (succ e) (data P Q J K e)).eqSymm.eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [ha,hb,h] using [subst_pairT,subst_weight,subst_data,subst_support,subst_cutoff]
  ipra_scope i sh Δ shifting [P,Q,J,K,d,U,w,e]
  have step := weighted_term P' Q' J' K' d' U' w' e' i ha hb h (Common.le_of_lt_succ hi)
  have eq := padded_convolution_body_at (Γ := Δ) P' Q' J' K' e' i
  exact (multiply_body_at paddedConvolutionBody (weight d' U' w' e') i (data P' Q' J' K' e')).eqTrans
    ((qmul_congr (.eqRefl _) eq).eqTrans (step.eqTrans (terms.allOpen.wk.impE hi).eqSymm))

#print axioms weighted_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
