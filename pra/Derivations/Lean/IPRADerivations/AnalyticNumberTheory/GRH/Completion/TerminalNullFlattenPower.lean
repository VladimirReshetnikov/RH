import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFlattenAdvance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFlattenInitial
import IPRADerivations.Foundations.BoundedInductTactic

/-! The actual polynomial power at every degree is a sum over words
of successive degrees. The identity uses canonical rational codes and
holds with zero padding even beyond the power's declared degree. -/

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

theorem path_prefix (A N B K j : PTm n)
    (hb : Γ ⊢[PRAAx] le (succ (K*N)) B) (hj : Γ ⊢[PRAAx] le j K) :
    Γ ⊢[PRAAx] pathAgrees (powerPrefix A N K j) A N B j := by
  ipra_binduct_upto j using [subst_pathAgrees,subst_powerPrefix]
  · exact path_initial _ _ _ _
  · ipra_step [ih,hi] with [hb,hj] using [subst_pathAgrees,subst_powerPrefix]
    have low := mul_le_mul_right (Syn.shift N) (le_of_lt (le_trans hi hj))
    exact path_advance _ _ _ _ _ ih (le_trans hi hj) (le_trans ((succ_monus_succ _ _).eqTrans low) hb)

theorem path_power (A N B K k : PTm n) (hb : Γ ⊢[PRAAx] le (succ (K*N)) B)
    (hk : Γ ⊢[PRAAx] lt k (succ (K*N))) :
    Γ ⊢[PRAAx] entry (power A N K) k ≐ pathSum A N B K k := by
  have h := (path_prefix A N B K K hb (le_refl _)).allE k
  simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,PTm.subst_succ,PTm.subst_mul,
    subst_entry,subst_pathSum,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] at h
  exact h.impE hk

theorem padded_path_power (A N B K k : PTm n) (hb : Γ ⊢[PRAAx] le (succ (K*N)) B) :
    Γ ⊢[PRAAx] RationalPolynomialBuffersGaussianEmbedding.padded (power A N K) (succ (K*N)) k ≐
      pathSum A N B K k := by
  ipra_cases (lt_or_le (K*N) k) as [high,low] with [hb]
  · exact (padded_outside _ _ _ high).eqTrans (path_sum_outside _ _ _ _ _ high).eqSymm
  have hk : _ ⊢[PRAAx] lt k (succ (K*N)) := (succ_monus_succ _ _).eqTrans low
  exact (padded_inside _ _ _ hk).eqTrans (path_power _ _ _ _ _ hb hk)

#print axioms path_prefix
#print axioms path_power
#print axioms padded_path_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
