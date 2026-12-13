import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiMinorCells
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotConvolution
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueInterlacing
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! Split a coefficient of the product of two buffers by
determinant word. At a fixed word at most one split survives,
regardless of the size of the radix or the coefficient buffer. -/

set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count)
open GaussianPolynomialDeterminant (wordCode)
open GaussianRationalHorner (qzero qmul canonical qmul_canonical canonical_congr subst_qmul subst_qzero)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient)
open GaussianRationalReciprocal (bound_congr bounded_negative bounded_product_one qone_bounded)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open TerminalFillingPolynomialMinor (signedTermAtDegree subst_signedTermAtDegree
  signed_term_at_matching_degree signed_term_at_other_degree termAddress)
open GaussianPolynomialDeterminantTerms (signPoint sign_even sign_odd)
open GaussianCoefficientNameBounds (bounded_radius_mono_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cut (P N e i : PTm n) :=
  RationalArithmetic.select (Signum.sg (monus (succ e) i)) qzero (exponentCoefficient P N i)

def piece (P N E b m e i t : PTm n) :=
  qmul (cut P N e i) (signedTermAtDegree E b m t (monus e i))

def place (E b m e t : PTm n) := monus e (termAddress E b m (wordCode m t) m)

ipra_subst cut [RationalArithmetic.subst_select,Signum.sg,subst_exponentCoefficient,subst_qzero]
ipra_subst piece [subst_qmul,subst_cut,subst_signedTermAtDegree]
ipra_subst place [TerminalFillingPolynomialMinor.subst_termAddress,GaussianPolynomialDeterminant.subst_wordCode]

theorem cut_inside (P N e i : PTm n) (h : Γ ⊢[PRAAx] le i e) :
    Γ ⊢[PRAAx] cut P N e i ≐ exponentCoefficient P N i :=
  RationalArithmetic.select_one _ _ _ (AnalyticNumberTheory.Totatives.sg_lt ((succ_monus_succ _ _).eqTrans h))

theorem cut_after (P N e i : PTm n) (h : Γ ⊢[PRAAx] lt e i) :
    Γ ⊢[PRAAx] cut P N e i ≐ qzero :=
  RationalArithmetic.select_zero _ _ _ (AnalyticNumberTheory.Totatives.sg_le h)

theorem away (P N E b m e i t : PTm n) (h : Γ ⊢[PRAAx] neg (i ≐ place E b m e t)) :
    Γ ⊢[PRAAx] piece P N E b m e i t ≐ qzero := by
  ipra_cases lt_or_le e i as [out,inside] with [h]
  · exact (qmul_congr (cut_after _ _ _ _ out) (.eqRefl _)).eqTrans (qmul_zero_left _)
  · refine (qmul_congr (.eqRefl _) (signed_term_at_other_degree _ _ _ _ _ ?_)).eqTrans
      (qmul_zero_right _)
    exact .impI (h.wk.impE ((Common.monus_monus_of_le inside.wk).eqSymm.eqTrans
      (congrMonus (.eqRefl _) Prf.hyp0.eqSymm)))

theorem zero_bound (A : PTm n) : Γ ⊢[PRAAx] bounded qzero A one :=
  bounded_radius_mono_same (le_refl one) (zero_le A) MetricTactics.bounded_qzero

theorem sign_bound (m w : PTm n) : Γ ⊢[PRAAx] bounded (signPoint m w) one one :=
  .orE (Foundations.RuntimePermutationWords.parity_cases m w)
    (bound_congr (sign_even m w Prf.hyp0).eqSymm (.eqRefl _) (.eqRefl _) qone_bounded)
    (bound_congr (sign_odd m w Prf.hyp0).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_negative _ _ _ (le_refl _) qone_bounded))

theorem signed_bound (E b m t e : PTm n) : Γ ⊢[PRAAx] bounded (signedTermAtDegree E b m t e) one one :=
  .orE (eq_or_ne (termAddress E b m (wordCode m t) m) e)
    (bound_congr (signed_term_at_matching_degree _ _ _ _ _ Prf.hyp0).eqSymm (.eqRefl _) (.eqRefl _)
      (sign_bound _ _))
    (bound_congr (signed_term_at_other_degree _ _ _ _ _ Prf.hyp0).eqSymm (.eqRefl _) (.eqRefl _)
      (zero_bound _))

theorem piece_bound (P N E b m e i t A : PTm n)
    (h : Γ ⊢[PRAAx] bounded (exponentCoefficient P N i) A one) :
    Γ ⊢[PRAAx] bounded (piece P N E b m e i t) A one := by
  have v : Γ ⊢[PRAAx] bounded (cut P N e i) A one :=
    .orE (lt_or_le e i)
      (bound_congr (cut_after _ _ _ _ Prf.hyp0).eqSymm (.eqRefl _) (.eqRefl _) (zero_bound _))
      (bound_congr (cut_inside _ _ _ _ Prf.hyp0).eqSymm (.eqRefl _) (.eqRefl _) h.wk)
  exact bound_congr (.eqRefl _) (show Γ ⊢[PRAAx] A*one ≐ A by ipra_ring) (.eqRefl _) (bounded_product_one v (signed_bound _ _ _ _ _))

#print axioms cut_inside
#print axioms cut_after
#print axioms away
#print axioms zero_bound
#print axioms sign_bound
#print axioms signed_bound
#print axioms piece_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short
