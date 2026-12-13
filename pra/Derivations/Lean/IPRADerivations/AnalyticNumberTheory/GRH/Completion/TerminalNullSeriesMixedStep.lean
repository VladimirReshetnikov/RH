import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedPrevious
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedSum

/-! Move the Euler factor from the coefficient degree to the next
power index by combining the two ways of marking a factor. -/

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
open RationalPolynomialProductGaussianEmbedding (product product_lookup subst_product)
open RationalPolynomialPowers (powerPrefix subst_powerPrefix prefix_succ)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem mark_recur (A N K i k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i K) (hk : Γ ⊢[PRAAx] le k N)
    (ih : Γ ⊢[PRAAx] eulerPrefix (powerPrefix A N K i) (markedPower A N K i) (i*N) N i) :
    Γ ⊢[PRAAx] multiply (natCode k) (entry (powerPrefix A N K (succ i)) k) ≐
      multiply (natCode (succ i)) (entry (markedPower A N K (succ i)) k) := by
  let P := powerPrefix A N K i
  let E := markWord A N
  have t := le_trans hk (le_add_left N (i*N))
  have lhs := (entry_congr (prefix_succ A N K i hi) (.eqRefl k)).eqTrans
    ((product_lookup _ _ _ _ _ t).eqTrans (coefficient_low_flip _ _ _ _ _ hk))
  have rhs : Γ ⊢[PRAAx] entry (markedPower A N K (succ i)) k ≐ coefficient E P (i*N) (succ N) k := by
    unfold markedPower
    ipra_rw [pred_succ] using [subst_entry,subst_product,subst_powerPrefix]
    exact (product_lookup _ _ _ _ _ t).eqTrans (coefficient_low_flip _ _ _ _ _ hk)
  refine (multiply_congr (.eqRefl _) lhs).eqTrans ((euler_coefficient _ _ _ _ _ _ _ ih hk).eqTrans ?_)
  refine (add_congr (.eqRefl _) (previous_mark A N K i k hi hk)).eqTrans ?_
  refine Prf.eqTrans ?_ (multiply_congr (.eqRefl _) rhs.eqSymm)
  ipra_rw [succ_eq_add_one i] using [subst_multiply,subst_natCode]
  refine (RationalAlgebra.add_commutative _ _).eqTrans (Prf.eqTrans ?_ (multiply_split_nat _ _ _).eqSymm)
  exact add_congr (.eqRefl _) ((multiply_commutative _ _).eqTrans
    (RationalSumConstants.multiply_one_right _ (RationalPolynomialProductGaussianEmbedding.coefficient_well_formed _ _ _ _ _))).eqSymm

#print axioms mark_recur

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
