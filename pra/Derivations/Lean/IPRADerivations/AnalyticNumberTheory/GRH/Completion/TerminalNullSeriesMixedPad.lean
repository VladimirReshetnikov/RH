import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedClip

/-! Write the convolution with the first polynomial explicitly zero
padded, even for the constant zeroth power. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open RationalFiniteSum (subst_sum)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalPolynomialProductGaussianEmbedding (coefficient subst_coefficient contribution_body_at contribution_inside contribution_outside)
open RationalPolynomialBuffersGaussianEmbedding (padded_inside padded_outside subst_padded)
open RationalPolynomialProductGaussianEmbedding (contributionBody)
open GaussianRationalPolynomialProduct (data subst_data)
open RationalArithmetic (select_zero select_one)
open Totatives (sg_lt sg_le)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coefficient_window (P A L N k : PTm n) :
    Γ ⊢[PRAAx] coefficient P A N (succ L) k ≐
      RationalFiniteSum.sum (paddedBody contributionBody) (succ k) (pairT (succ L) (data P A N k)) := by
  ipra_cases (lt_or_le L k) as [h,t]
  · exact (padded_body_sum _ _ _ _ (le_trans h (le_succ_self _))).eqSymm
  refine (coefficient_clip _ _ _ _ _ (Common.succ_le_succ t)).eqTrans ?_
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  ipra_enter [hi] with [t] using [subst_pairT,subst_data]
  exact ((padded_body_at _ _ _ _).eqTrans (select_one _ _ _ (sg_lt (le_trans hi (Common.succ_le_succ t))))).eqSymm

theorem window_cell (P A L N k i : PTm n) (h : Γ ⊢[PRAAx] le i k) (hk : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] inst2 (paddedBody contributionBody) i (pairT (succ L) (data P A N k)) ≐
      multiply (RationalPolynomialBuffersGaussianEmbedding.padded P (succ L) i) (entry A (monus k i)) := by
  refine (padded_body_at _ _ _ _).eqTrans ?_
  ipra_cases (lt_or_le i (succ L)) as [inside,late] with [h,hk]
  · refine (select_one _ _ _ (sg_lt inside)).eqTrans ((contribution_body_at _ _ _ _ _).eqTrans
      ((contribution_inside _ _ _ _ _ h).eqTrans ?_))
    exact multiply_congr (padded_inside _ _ _ inside).eqSymm
      (padded_inside _ _ _ (Common.lt_succ_of_le (le_trans (Common.monus_le_self _ _) hk)))
  exact (select_zero _ _ _ (sg_le late)).eqTrans ((multiply_congr (padded_outside _ _ _ late)
    (.eqRefl _)).eqTrans (multiply_zero_left _)).eqSymm

#print axioms coefficient_window
#print axioms window_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
