import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedCommute
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedEuler

/-! A marked increment can be interchanged with the last unmarked
increment. At the empty power the scalar factor is zero. -/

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

def markedPower (A N K i : PTm n) :=
  product (powerPrefix A N K (pred i)) (markWord A N) (pred i*N) N
ipra_subst markedPower

theorem previous_mark (A N K i k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i K) (hk : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] multiply (natCode i) (coefficient A (markedPower A N K i) (i*N) (succ N) k) ≐
      multiply (natCode i) (coefficient (markWord A N) (powerPrefix A N K i) (i*N) (succ N) k) := by
  ipra_cases (zero_or_succ i) as [z,pos] with [hi,hk]
  · ipra_rw [z] using [subst_natCode,subst_coefficient,subst_markedPower,subst_powerPrefix,subst_multiply]
    exact (multiply_zero_left _).eqTrans (multiply_zero_left _).eqSymm
  have h : _ ⊢[PRAAx] lt (pred i) K := le_trans (le_congr pos (.eqRefl _) (le_refl i)) (le_of_lt hi)
  unfold markedPower
  ipra_rw [pos,pred_succ,prefix_succ _ _ _ _ h,succ_mul] using
    [subst_product,subst_powerPrefix,subst_coefficient,subst_natCode,subst_multiply]
  exact multiply_congr (.eqRefl _) (swap_increments _ _ _ _ _ _ hk)

#print axioms previous_mark

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
