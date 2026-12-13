import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearJetPadding

/-! Coefficients of the undivided row are canonical even when
there are no slots or the requested index is outside the buffer. -/

set_option autoImplicit false
set_option maxHeartbeats 1270000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalHorner (qzero canonical canonical_congr subst_canonical)
open GaussianRationalSyntheticDivision (qone qzero_canonical qone_canonical)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_inside exponent_outside)
open TerminalFillingKronecker (totalDegree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem prefix_canonical (M m b H A i j : PTm n) :
    Γ ⊢[PRAAx] canonical (exponentCoefficient (linearPrefix M m b H A i) (totalDegree A i * H) j) := by
  ipra_cases (zero_or_succ i) as [base,step]
  · ipra_rw [base,linear_prefix_zero M m b H A,degree_zero A,zero_mul H]
      using [subst_canonical,subst_exponentCoefficient,subst_linearPrefix,totalDegree]
    ipra_cases (lt_or_le zero j) as [large,small]
    · exact canonical_congr (exponent_outside _ _ _ large) qzero_canonical
    · exact canonical_congr ((exponent_inside _ _ _ small).eqTrans
        ((entry_congr (.eqRefl _) (le_antisymm (Common.monus_le_self zero j) (zero_le _))).eqTrans
          (GaussianRationalMonicReduction.singleton_lookup _))) qone_canonical
  · ipra_rw [step,linear_prefix_step M m b H A (PTm.pred i),degree_succ A (PTm.pred i),add_mul]
      using [subst_canonical,subst_exponentCoefficient,subst_linearPrefix,totalDegree]
    exact canonical_congr (product_padded_convolution _ _ _ _ _) (sum_canonical _ _ _)

#print axioms prefix_canonical

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
