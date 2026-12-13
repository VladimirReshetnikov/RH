import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedCell
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumAdditivity

/-! The rational Euler product rule at every low coefficient. -/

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
open GaussianRationalSyntheticBounds (natCode natCode_add subst_natCode)
open RationalArithmetic (add subst_add multiply_guard)
open RationalAlgebra (add_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode subst_sequence)
open RationalPolynomialProductGaussianEmbedding (contribution subst_contribution)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem euler_coefficient (A P Q L N u k : PTm n)
    (h : Γ ⊢[PRAAx] eulerPrefix P Q L N u) (hk : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] multiply (natCode k) (coefficient A P L (succ N) k) ≐
      add (coefficient (markWord A N) P L (succ N) k)
        (multiply (natCode u) (coefficient A Q L (succ N) k)) := by
  refine (RationalSumLinearity.sum_homogeneous contributionBody (succ N) (natCode k)
    (data A P L k)).eqSymm.eqTrans ?_
  refine Prf.eqTrans ?_ (add_congr (.eqRefl _) (RationalSumLinearity.sum_homogeneous
    contributionBody (succ N) (natCode u) (data A Q L k)))
  refine Prf.eqTrans ?_ (RationalSumAdditivity.sum_additive _ _ _ _ _)
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  ipra_enter [hi] with [h,hk] using [subst_pairT,subst_natCode,subst_data,subst_markWord,subst_eulerPrefix]
  refine (RationalSumLinearity.scaled_term _ _ _ _).eqTrans
    ((multiply_congr (.eqRefl _) (contribution_body_at _ _ _ _ _)).eqTrans ?_)
  refine (euler_cell _ _ _ _ _ _ _ _ h hk hi).eqTrans (Prf.eqTrans ?_
    (RationalSumAdditivity.added_term _ _ _ _ _).eqSymm)
  exact add_congr (contribution_body_at _ _ _ _ _).eqSymm ((RationalSumLinearity.scaled_term _ _ _ _).eqTrans
    (multiply_congr (.eqRefl _) (contribution_body_at _ _ _ _ _))).eqSymm

#print axioms euler_coefficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
