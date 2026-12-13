import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFlattenSlice

/-! The spare digits above the prefix polynomial degree contribute
only zero blocks. This permits a single radix at every step. -/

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

theorem path_sum_outside (A N B i k : PTm n) (h : Γ ⊢[PRAAx] lt (i*N) k) :
    Γ ⊢[PRAAx] pathSum A N B i k ≐ scalarZero := by
  refine sum_of_zero _ _ _ ?_
  ipra_enter [_hw] with [h] using [subst_pathData,subst_scalarZero]
  exact (path_body_at _ _ _ _ _ _).eqTrans (path_value_outside _ _ _ _ _ _ h)

theorem path_blocks_tail (A N B i k t : PTm n)
    (hk : Γ ⊢[PRAAx] le k (succ i*N))
    (hb : Γ ⊢[PRAAx] le (succ (i*N)+t) B) :
    Γ ⊢[PRAAx] pathBlocks A N B i k (succ (i*N)+t) ≐
      pathBlocks A N B i k (succ (i*N)) := by
  ipra_induct_upto t using [subst_pathBlocks]
  · ipra_rw [add_zero] using [subst_pathBlocks]
  · ipra_step [ih,hi] with [hk,hb] using [subst_pathBlocks]
    ipra_scope j sh Δ shifting [A,N,B,i,k]
    let d := succ (i'*N') + j
    have hd : Δ ⊢[PRAAx] lt d B' :=
      le_trans (le_congr (add_succ _ _) (.eqRefl _) (add_le_add_left _ hi)) hb
    have z := (path_slice A' N' B' i' k' d (le_trans (Common.one_le_succ _) hd) hd hk).eqTrans
      ((multiply_congr (path_sum_outside _ _ _ _ _ (le_add_right _ _)) (.eqRefl _)).eqTrans
        (multiply_zero_left _))
    ipra_rw [add_succ (succ (i'*N')) j] using [subst_pathBlocks]
    exact (path_blocks_step _ _ _ _ _ _).eqTrans
      ((RationalAlgebra.add_congr (.eqRefl _) z).eqTrans
        ((add_zero_right _ (sum_well_formed _ _ _)).eqTrans ih))

#print axioms path_sum_outside
#print axioms path_blocks_tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
