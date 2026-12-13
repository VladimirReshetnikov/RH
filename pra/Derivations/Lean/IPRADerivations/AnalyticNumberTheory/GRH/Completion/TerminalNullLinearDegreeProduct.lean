import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreeSupport

/-! A live Cauchy coefficient has a live split. Adding its two decoded
multi-indices preserves the total degree because it fits the common radix. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_outside)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianRationalNonzeroSummand (first_nonzero_of_sum firstNonzero)
open GaussianRationalPolynomialProduct (product subst_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem degree_product_word (P Q J K T U a b e : PTm n)
    (ha : Γ ⊢[PRAAx] degreeSupport P J T U a)
    (hb : Γ ⊢[PRAAx] degreeSupport Q K T U b)
    (room : Γ ⊢[PRAAx] le (a+b) T)
    (live : Γ ⊢[PRAAx] neg (exponentCoefficient (product P Q J K) (J+K) e ≐ qzero)) :
    Γ ⊢[PRAAx] degreeWord T U e (a+b) := by
  let i := firstNonzero paddedConvolutionBody (succ e) (GaussianRationalLowCoefficientConvolution.data P Q J K e)
  have h := first_nonzero_of_sum (Γ := Γ) paddedConvolutionBody (succ e) (GaussianRationalLowCoefficientConvolution.data P Q J K e)
    (.impI (live.wk.impE ((product_padded_convolution _ _ _ _ _).eqTrans Prf.hyp0)))
  have nz : Γ ⊢[PRAAx] neg (paddedConvolutionTerm P Q J K e i ≐ qzero) :=
    .impI (h.andE₂.wk.impE ((padded_convolution_body_at _ _ _ _ _ _).eqTrans Prf.hyp0))
  have wa := degree_support_at P J T U a i ha (.impI (nz.wk.impE
    ((qmul_congr Prf.hyp0 (.eqRefl _)).eqTrans (qmul_zero_left _))))
  have wb := degree_support_at Q K T U b (monus e i) hb (.impI (nz.wk.impE
    ((qmul_congr (.eqRefl _) Prf.hyp0).eqTrans (qmul_zero_right _))))
  have e' : Γ ⊢[PRAAx] e ≐ i + monus e i := eq_add_of_le (Common.le_of_lt_succ h.andE₁)
  ipra_rw [e'] using [subst_degreeWord]
  exact degree_word_add _ _ _ _ _ _ wa wb room

theorem degree_support_product (P Q J K T U a b : PTm n)
    (ha : Γ ⊢[PRAAx] degreeSupport P J T U a)
    (hb : Γ ⊢[PRAAx] degreeSupport Q K T U b)
    (room : Γ ⊢[PRAAx] le (a+b) T) :
    Γ ⊢[PRAAx] degreeSupport (product P Q J K) (J+K) T U (a+b) := by
  unfold degreeSupport
  ipra_enter [_he,live] with [ha,hb,room] using [subst_degreeSupport,subst_product,
    subst_exponentCoefficient,subst_qzero,subst_degreeWord]
  exact degree_product_word _ _ _ _ _ _ _ _ _ ha hb room live

#print axioms degree_product_word
#print axioms degree_support_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
