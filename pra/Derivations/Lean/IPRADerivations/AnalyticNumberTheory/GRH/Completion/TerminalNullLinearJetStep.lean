import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearJetWindow

/-! When a slot is appended, its factorial denominator multiplies
the previous weight. The width grows by the degree of that slot. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient data subst_data)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPolynomialProduct (product subst_product)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Probability.SortingBound (fact_pos)
open TerminalJetDivisibility (multiFact multiFact_succ subst_multiFact)
open TerminalFillingKronecker (totalDegree)
open Products (fact)
open GaussianRationalMonicReduction (singleton_length)
open GaussianRationalSyntheticDivision (qone)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem divided_scale_zero (M m b H A : PTm n) :
    Γ ⊢[PRAAx] scaledWindow (dividedPrefix M m b H A zero) (linearPrefix M m b H A zero)
      (totalDegree A zero * H) (reciprocalWeight (multiFact A zero)) := by
  have init : Γ ⊢[PRAAx] multiFact A zero ≐ one := prod_zero _ _
  have deg := (congrMul (degree_zero (Γ := Γ) A) (.eqRefl H)).eqTrans (zero_mul _)
  ipra_rw [divided_prefix_zero M m b H A,linear_prefix_zero M m b H A,init,deg]
    using [subst_scaledWindow,subst_reciprocalWeight]
  unfold scaledWindow
  ipra_enter [_hi] using [subst_dividedSeed,subst_reciprocalWeight,one,
    GaussianRationalMonicReduction.subst_singleton,GaussianRationalSyntheticDivision.subst_qone,
    subst_exponentCoefficient,subst_qmul]
  exact linear_scaled_coefficient _ _ _ _ (singleton_length _)

theorem reciprocal_step (A i : PTm n) :
    Γ ⊢[PRAAx] reciprocalWeight (multiFact A (succ i)) ≐
      qmul (reciprocalWeight (multiFact A i)) (reciprocalWeight (fact (entry A i))) := by
  ipra_rw [multiFact_succ A i] using [subst_reciprocalWeight]
  exact reciprocal_product _ _ (multi_factorial_positive _ _) (fact_pos _)

theorem divided_scale_next (M m b H A i : PTm n)
    (h : Γ ⊢[PRAAx] scaledWindow (dividedPrefix M m b H A i) (linearPrefix M m b H A i)
      (totalDegree A i * H) (reciprocalWeight (multiFact A i))) :
    Γ ⊢[PRAAx] scaledWindow (dividedPrefix M m b H A (succ i)) (linearPrefix M m b H A (succ i))
      (totalDegree A (succ i) * H) (reciprocalWeight (multiFact A (succ i))) := by
  have deg := (congrMul (degree_succ (Γ := Γ) A i) (.eqRefl H)).eqTrans (add_mul _ _ _)
  ipra_rw [divided_prefix_step M m b H A i,linear_prefix_step M m b H A i,deg,reciprocal_step A i]
    using [subst_scaledWindow]
  unfold scaledWindow
  ipra_enter [_hi] with [h] using [subst_dividedAppend,subst_linearAppend,subst_linearPrefix,
    subst_dividedPrefix,totalDegree,subst_reciprocalWeight,subst_multiFact,subst_qmul,subst_entry,
    fact,subst_scaledWindow,subst_exponentCoefficient]
  exact scaled_product_coefficient _ _ _ _ _ _ _ _ _ (scaled_window_all _ _ _ _ h)
    (divided_factor_coefficients _ _ _ _ _ _)

#print axioms divided_scale_zero
#print axioms reciprocal_step
#print axioms divided_scale_next

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
