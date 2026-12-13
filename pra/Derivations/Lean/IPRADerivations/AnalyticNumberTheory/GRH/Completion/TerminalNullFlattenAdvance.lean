import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFlattenPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFlattenTail

/-! Use the tail estimate to advance the entire prefix polynomial
while keeping a common radix for the degree choices. -/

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
open RationalPolynomialProductGaussianEmbedding (coefficient_zero coefficient_succ subst_coefficient)
open RationalGaussianRealPart (rational_sum_zero)
open TerminalJetExponential (add_zero_right)
open RationalFiniteSum (sum_well_formed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem path_next_at (P A N B i k : PTm n)
    (h : Γ ⊢[PRAAx] pathAgrees P A N B i) (hk : Γ ⊢[PRAAx] le k (succ i*N))
    (hb : Γ ⊢[PRAAx] le (succ (i*N)) B) :
    Γ ⊢[PRAAx] entry (product P A (i*N) N) k ≐ pathSum A N B (succ i) k := by
  refine (product_lookup _ _ _ _ _ (le_congr (.eqRefl _) (succ_mul i N) hk)).eqTrans ?_
  refine (path_successor_blocks _ _ _ _ _ _ _ h hk (le_refl _) hb).eqTrans ?_
  have cap := eq_add_of_le hb
  have tail := path_blocks_tail A N B i k _ hk (le_congr cap (.eqRefl _) (le_refl _))
  refine tail.eqSymm.eqTrans ?_
  unfold pathSum pathBlocks
  exact RationalSumSegments.sum_congr _
    ((congrMul cap.eqSymm (.eqRefl _)).eqTrans
      ((mul_comm _ _).eqTrans (pw_succ _ _).eqSymm)) (.eqRefl _)

theorem path_advance (A N B K i : PTm n)
    (h : Γ ⊢[PRAAx] pathAgrees (powerPrefix A N K i) A N B i)
    (hi : Γ ⊢[PRAAx] lt i K) (hb : Γ ⊢[PRAAx] le (succ (i*N)) B) :
    Γ ⊢[PRAAx] pathAgrees (powerPrefix A N K (succ i)) A N B (succ i) := by
  ipra_rw [prefix_succ A N K i hi] using [subst_pathAgrees]
  unfold pathAgrees
  ipra_enter [hk] with [h,hb] using [subst_pathAgrees,subst_product,subst_pathSum,subst_powerPrefix]
  exact path_next_at _ _ _ _ _ _ h (Common.le_of_lt_succ hk) hb

#print axioms path_next_at
#print axioms path_advance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
