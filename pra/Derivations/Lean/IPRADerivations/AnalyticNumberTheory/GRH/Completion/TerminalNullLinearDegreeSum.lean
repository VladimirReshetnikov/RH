import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreeProduct

/-! The zero buffer has empty support. Adding two buffers cannot
introduce any new exponent into their union. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_outside)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalSyntheticDivision (qadd_congr qzero_add qzero_canonical)
open GaussianRationalPolynomialBuffers (added zeros subst_zeros subst_added)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem degree_support_zeros (J T U k : PTm n) :
    Γ ⊢[PRAAx] degreeSupport (zeros (succ J)) J T U k := by
  unfold degreeSupport
  ipra_enter [_he,live] using [subst_zeros,subst_exponentCoefficient,subst_degreeWord,subst_qzero]
  exact .botE _ (live.impE (linear_zero_coefficient _ _))

theorem degree_sum_word (P Q J T U k e : PTm n)
    (ha : Γ ⊢[PRAAx] degreeSupport P J T U k)
    (hb : Γ ⊢[PRAAx] degreeSupport Q J T U k)
    (live : Γ ⊢[PRAAx] neg (exponentCoefficient (added P Q (succ J)) J e ≐ qzero)) :
    Γ ⊢[PRAAx] degreeWord T U e k := by
  ipra_cases (eq_or_ne (exponentCoefficient P J e) qzero) as [z,nz] with [ha,hb,live]
  · refine degree_support_at _ _ _ _ _ _ hb (.impI (live.wk.impE ?_))
    exact (linear_add_coefficient _ _ _ _).eqTrans
      ((qadd_congr z.wk Prf.hyp0).eqTrans (qzero_add _ qzero_canonical))
  · exact degree_support_at _ _ _ _ _ _ ha nz

theorem degree_support_add (P Q J T U k : PTm n)
    (ha : Γ ⊢[PRAAx] degreeSupport P J T U k)
    (hb : Γ ⊢[PRAAx] degreeSupport Q J T U k) :
    Γ ⊢[PRAAx] degreeSupport (added P Q (succ J)) J T U k := by
  unfold degreeSupport
  ipra_enter [_he,live] with [ha,hb] using [subst_degreeSupport,subst_added,
    subst_exponentCoefficient,subst_qzero,subst_degreeWord]
  exact degree_sum_word _ _ _ _ _ _ _ ha hb live

#print axioms degree_support_zeros
#print axioms degree_sum_word
#print axioms degree_support_add

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
