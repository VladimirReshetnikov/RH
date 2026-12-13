import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkSupport

/-! Regular support survives multiplication. Every nonzero Cauchy term
identifies a pair of regular indices even when the product degree is large. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalLowCoefficientConvolution (data exponentCoefficient subst_exponentCoefficient)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianRationalNonzeroSummand (first_nonzero_of_sum firstNonzero)
open GaussianRationalPolynomialProduct (product subst_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem live_split (P Q J K d U e i : PTm n)
    (ha : Γ ⊢[PRAAx] support P J d U) (hb : Γ ⊢[PRAAx] support Q K d U)
    (nz : Γ ⊢[PRAAx] neg (paddedConvolutionTerm P Q J K e i ≐ qzero)) :
    Γ ⊢[PRAAx] regular d U i ⋏ regular d U (monus e i) := by
  refine .andI (support_at _ _ _ _ _ ha ?_) (support_at _ _ _ _ _ hb ?_)
  · exact .impI (nz.wk.impE ((qmul_congr Prf.hyp0 (.eqRefl _)).eqTrans (qmul_zero_left _)))
  · exact .impI (nz.wk.impE ((qmul_congr (.eqRefl _) Prf.hyp0).eqTrans (qmul_zero_right _)))

theorem regular_product (P Q J K d U e : PTm n)
    (ha : Γ ⊢[PRAAx] support P J d U) (hb : Γ ⊢[PRAAx] support Q K d U)
    (live : Γ ⊢[PRAAx] neg (exponentCoefficient (product P Q J K) (J+K) e ≐ qzero)) :
    Γ ⊢[PRAAx] regular d U e := by
  let i := firstNonzero paddedConvolutionBody (succ e) (data P Q J K e)
  have h := first_nonzero_of_sum (Γ := Γ) paddedConvolutionBody (succ e) (data P Q J K e)
    (.impI (live.wk.impE ((product_padded_convolution _ _ _ _ _).eqTrans Prf.hyp0)))
  have nz : Γ ⊢[PRAAx] neg (paddedConvolutionTerm P Q J K e i ≐ qzero) :=
    .impI (h.andE₂.wk.impE ((padded_convolution_body_at _ _ _ _ _ _).eqTrans Prf.hyp0))
  have pair := live_split _ _ _ _ _ _ _ _ ha hb nz
  have eq : Γ ⊢[PRAAx] e ≐ i + monus e i := eq_add_of_le (Common.le_of_lt_succ h.andE₁)
  ipra_rw [eq] using [subst_regular]
  exact regular_add _ _ _ _ pair.andE₁ pair.andE₂

theorem support_product (P Q J K d U : PTm n)
    (ha : Γ ⊢[PRAAx] support P J d U) (hb : Γ ⊢[PRAAx] support Q K d U) :
    Γ ⊢[PRAAx] support (product P Q J K) (J+K) d U := by
  unfold support
  ipra_enter [_he,live] with [ha,hb] using [subst_support,subst_product,
    subst_exponentCoefficient,subst_qzero,subst_regular]
  exact regular_product _ _ _ _ _ _ _ ha hb live

#print axioms live_split
#print axioms regular_product
#print axioms support_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
