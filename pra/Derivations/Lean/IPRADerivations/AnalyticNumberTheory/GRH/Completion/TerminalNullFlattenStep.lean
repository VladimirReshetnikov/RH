import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffNormal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainHomogeneous
import IPRADerivations.Foundations.RuntimeWordAppend

/-! A word records the cumulative degrees before the factors of a power.
A backward step or a jump beyond the underlying polynomial gives zero. -/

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

def jumpValue (A N d k : PTm n) :=
  select (eqb (monus d k) zero) scalarZero (RationalPolynomialBuffersGaussianEmbedding.padded A (succ N) (monus k d))
ipra_subst jumpValue [RationalPolynomialBuffersGaussianEmbedding.subst_padded]

def pathOutput (A N i s k : PTm n) :=
  select (eqb (monus k (i*N)) zero) scalarZero
    (select (eqb i zero) (multiply (sndT s) (jumpValue A N (fstT s) k)) scalarOne)
ipra_subst pathOutput

theorem jump_live (A N d k : PTm n) (h : Γ ⊢[PRAAx] le d k) :
    Γ ⊢[PRAAx] jumpValue A N d k ≐ RationalPolynomialBuffersGaussianEmbedding.padded A (succ N) (monus k d) :=
  select_one _ _ _ (eqb_of_eq h)

theorem jump_back (A N d k : PTm n) (h : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] jumpValue A N d k ≐ scalarZero :=
  select_zero _ _ _ (eqb_of_ne (.impI (le_lt_absurd _ Prf.hyp0 h.wk)))

theorem path_step (A N i s k : PTm n) (h : Γ ⊢[PRAAx] le k (succ i*N)) :
    Γ ⊢[PRAAx] pathOutput A N (succ i) s k ≐ multiply (sndT s) (jumpValue A N (fstT s) k) :=
  (select_one _ _ _ (eqb_of_eq h)).eqTrans (select_zero _ _ _ (eqb_of_ne (.impI (succ_ne_zero Prf.hyp0))))

#print axioms jump_live
#print axioms jump_back
#print axioms path_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
