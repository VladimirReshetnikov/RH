import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFlattenAppend
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFlattenBlocks

/-! Extract the high digit's weight and identify the original rational
convolution summand, including both guards. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append subst_append digit_new digit_before)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (select subst_select select_zero select_one multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalPolynomialBuffersGaussianEmbedding (padded padded_inside padded_outside subst_padded)
open RationalPolynomialPowers (powerPrefix subst_powerPrefix prefix_zero prefix_succ power)
open RationalPolynomialProductGaussianEmbedding
  (contribution contribution_inside contribution_outside product_lookup product subst_product)
open RationalFiniteSum (subst_sum)
open TerminalJetChain (sum_of_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem path_slice (A N B i k d : PTm n) (hb : Γ ⊢[PRAAx] le one B)
    (hd : Γ ⊢[PRAAx] lt d B) (hk : Γ ⊢[PRAAx] le k (succ i*N)) :
    Γ ⊢[PRAAx] pathSlice A N B i k d ≐ multiply (pathSum A N B i d) (jumpValue A N d k) := by
  refine Prf.eqTrans ?_ (multiply_commutative _ _)
  refine Prf.eqTrans ?_ (RationalSumLinearity.sum_homogeneous _ _ _ _)
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  ipra_enter [hw] with [hb,hd,hk] using [subst_pathData,subst_pairT,subst_jumpValue]
  refine (GaussianRationalFiniteProduct.offset_at _ _ _ _).eqTrans ((path_body_at _ _ _ _ _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ (RationalSumLinearity.scaled_term _ _ _ _).eqSymm
  ipra_scope w sh Δ shifting [A,N,B,i,k,d]
  ipra_rw [add_comm (d'*pw B' i') w] using [subst_pathValue]
  refine (path_append A' N' B' w i' d' k' hb hw hd hk).eqTrans ((multiply_commutative _ _).eqTrans ?_)
  exact multiply_congr (.eqRefl _) (path_body_at _ _ _ _ _ _).eqSymm

theorem contribution_jump (P A N k d : PTm n) :
    Γ ⊢[PRAAx] RationalPolynomialProductGaussianEmbedding.contribution P A N k d ≐
      multiply (entry P d) (jumpValue A N d k) := by
  ipra_cases (lt_or_le k d) as [late,early]
  · exact (contribution_outside _ _ _ _ _ late).eqTrans
      ((multiply_congr (.eqRefl _) (jump_back _ _ _ _ late)).eqTrans (multiply_zero_right _)).eqSymm
  exact (contribution_inside _ _ _ _ _ early).eqTrans
    (multiply_congr (.eqRefl _) (jump_live _ _ _ _ early).eqSymm)

#print axioms path_slice
#print axioms contribution_jump

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
