import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFlattenSlice

/-! Induct on the left polynomial index. The partial convolution is
exactly the prefix of all paths ending with one of the retained digits. -/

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

def pathAgrees (P A N B i : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift i * Syn.shift N)) ⟶
    entry (Syn.shift P) (var 0) ≐ pathSum (Syn.shift A) (Syn.shift N) (Syn.shift B)
      (Syn.shift i) (var 0))
ipra_subst pathAgrees [Syn.subst_shift,Syn.shift_subst]

theorem path_successor_blocks (P A N B i k t : PTm n)
    (h : Γ ⊢[PRAAx] pathAgrees P A N B i) (hk : Γ ⊢[PRAAx] le k (succ i*N))
    (ht : Γ ⊢[PRAAx] le t (succ (i*N))) (hb : Γ ⊢[PRAAx] le t B) :
    Γ ⊢[PRAAx] RationalPolynomialProductGaussianEmbedding.coefficient P A N t k ≐
      pathBlocks A N B i k t := by
  ipra_induct_upto t using [subst_coefficient,subst_pathBlocks]
  · refine (coefficient_zero _ _ _ _).eqTrans ?_
    unfold pathBlocks
    exact ((RationalSumSegments.sum_congr _ (zero_mul _) (.eqRefl _)).eqTrans
      (RationalGaussianRealPart.rational_sum_zero _ _)).eqSymm
  · ipra_step [ih,hi] with [ht,hb,hk,h] using [subst_coefficient,subst_pathBlocks,subst_pathAgrees]
    refine (coefficient_succ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (path_blocks_step _ _ _ _ _ _).eqSymm)
    refine RationalAlgebra.add_congr ih ?_
    ipra_scope d sh Δ shifting [A,N,B,i,k,P]
    have dB := le_trans hi hb
    have pos := le_trans (Common.one_le_succ d) dB
    have term : Δ ⊢[PRAAx] entry P' d ≐ pathSum A' N' B' i' d := by
      have read := h.allE d
      simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,PTm.subst_succ,PTm.subst_mul,
        subst_entry,subst_pathSum,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] at read
      exact read.impE (le_trans hi ht)
    exact (contribution_jump _ _ _ _ _).eqTrans ((multiply_congr term (.eqRefl _)).eqTrans
      (path_slice _ _ _ _ _ _ pos dB hk).eqSymm)

#print axioms path_successor_blocks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
