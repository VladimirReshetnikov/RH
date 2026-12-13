import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftLocal
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumReversal

/-! Truncate the scalar convolution at the requested degree. -/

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
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coefficient_clip (P A N k t : PTm n) (h : Γ ⊢[PRAAx] le (succ k) t) :
    Γ ⊢[PRAAx] coefficient P A N t k ≐ coefficient P A N (succ k) k := by
  let f := RationalPolynomialProductGaussianEmbedding.contributionBody
  let x := GaussianRationalPolynomialProduct.data P A N k
  have z : Γ ⊢[PRAAx] RationalFiniteSum.sum (offB f) (monus t (succ k)) (pairT (succ k) x) ≐ scalarZero := by
    apply TerminalJetChain.sum_of_zero
    ipra_enter [_hi] using [subst_scalarZero,subst_pairT]
    refine (GaussianRationalFiniteProduct.offset_at _ _ _ _).eqTrans ?_
    unfold x
    simp only [GaussianRationalPolynomialProduct.subst_data]
    exact (contribution_body_at _ _ _ _ _).eqTrans (contribution_outside _ _ _ _ _ (le_add_right _ _))
  exact (RationalSumSegments.sum_congr f (eq_add_of_le h) (.eqRefl x)).eqTrans
    ((RationalSumSegments.split _ _ _ _).eqTrans ((RationalAlgebra.add_congr (.eqRefl _) z).eqTrans
      (TerminalJetExponential.add_zero_right _ (RationalFiniteSum.sum_well_formed _ _ _))))

#print axioms coefficient_clip

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
