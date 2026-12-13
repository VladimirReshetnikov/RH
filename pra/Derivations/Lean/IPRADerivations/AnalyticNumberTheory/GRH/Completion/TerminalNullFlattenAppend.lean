import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFlattenState

/-! Appending a degree keeps the lower digits fixed. The new
contribution is the old path times a single polynomial coefficient. -/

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

theorem path_before (A N B w i d : PTm n) (hb : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] pathState A N B (append B i w d) i ≐ pathState A N B w i := by
  suffices h : ∀ j : PTm n, (Γ ⊢[PRAAx] le j i) →
      (Γ ⊢[PRAAx] pathState A N B (append B i w d) j ≐ pathState A N B w j) from h i (le_refl _)
  intro j hj
  ipra_induct_upto j using [subst_pathState,subst_append]
  · exact (path_state_zero _ _ _ _).eqTrans (path_state_zero _ _ _ _).eqSymm
  · ipra_step [ih,hi] with [hb,hj] using [subst_pathState,subst_append]
    refine (path_state_next _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (path_state_next _ _ _ _ _).eqSymm)
    have hit := digit_before (Syn.shift B) (Syn.shift i) (Syn.shift w) (Syn.shift d) _ hb (le_trans hi hj)
    unfold pathValue
    ipra_rw [hit,ih] using [subst_pathOutput]

theorem path_append (A N B w i d k : PTm n) (hb : Γ ⊢[PRAAx] le one B)
    (hw : Γ ⊢[PRAAx] lt w (pw B i)) (hd : Γ ⊢[PRAAx] lt d B)
    (hk : Γ ⊢[PRAAx] le k (succ i*N)) :
    Γ ⊢[PRAAx] pathValue A N B (append B i w d) (succ i) k ≐
      multiply (pathValue A N B w i d) (jumpValue A N d k) := by
  unfold pathValue
  refine (path_step _ _ _ _ _ hk).eqTrans ?_
  ipra_rw [path_state_next,digit_new B i w d hb hw hd] using
    [subst_fstT,subst_sndT,subst_pathValue,subst_jumpValue,subst_multiply]
  ipra_rw [fst_pair,snd_pair] using [subst_jumpValue,subst_multiply]
  unfold pathValue
  ipra_rw [path_before A N B w i d hb] using [subst_pathOutput,subst_multiply]

#print axioms path_before
#print axioms path_append

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
