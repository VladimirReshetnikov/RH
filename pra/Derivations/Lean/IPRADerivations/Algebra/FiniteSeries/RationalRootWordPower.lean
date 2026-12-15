import IPRADerivations.Algebra.FiniteSeries.RationalRootWordProduct
import IPRADerivations.Foundations.BoundedInductTactic

/-! # Powers of packed multivariable polynomials

At exponent j the rational product program stores j M + 1 coefficients.
Compare with a fixed packed length throughout, extending the shorter
polynomial by zero. The exponent is a term of iPRA. -/

set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_decode)
open LeanProofs.IPRA.Analysis.GaussianRationalMonicReduction (singleton)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarOne)
open LeanProofs.IPRA.Analysis.RationalPolynomialBuffersGaussianEmbedding
  (padded padded_inside padded_outside subst_padded)
open LeanProofs.IPRA.Analysis.RationalPolynomialPowers (powerPrefix power subst_powerPrefix prefix_zero prefix_succ)
open LeanProofs.IPRA.Analysis.RationalPolynomialProductGaussianEmbedding (subst_product)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_word_singleton_at (p k F R S X d U i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) (hi : Γ ⊢[PRAAx] lt i (wordLength d U)) :
    Γ ⊢[PRAAx] scaledWordAt p k F R S X d U i (padded (singleton scalarOne) one i)
      (entry (jetUnit (pw p k) F R S (wordLength d U)) i) := by
  ipra_cases (zero_or_succ i) as [z,s] with [hp,hq,hF,hR,hi]
  · have a := scaled_singleton_at p k F R S X _ _ hp hq hF hR hi
    have eq := (congrAp2 quoF z (.eqRefl (wordBlock d U))).eqTrans (quo_zero _)
    have ok := (congrInst2 wordMask z (.eqRefl (pairT d U))).eqTrans (word_mask_zero d U)
    refine .andI ?_ (.impI (.botE _ (Prf.hyp0.impE ok.wk)))
    ipra_rw [eq.eqTrans z.eqSymm] using [subst_scaledEntry]
    exact a
  · refine scaled_slot_zero hp (padded_outside _ _ _ (le_congr (.eqRefl _) s.eqSymm
      (Common.one_le_succ _))) ((sequence_decode constantBody hi).eqTrans ?_)
    ipra_rw [s] using [subst_inst2]
    exact constant_succ _ _ _ _

private theorem scaled_word_power_step (p k F R S X d U M A B K j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (ha : Γ ⊢[PRAAx] scaledWords p k F R S X d U A B)
    (hn : Γ ⊢[PRAAx] le (wordLength d U) (succ M)) (hj : Γ ⊢[PRAAx] lt j K)
    (ih : Γ ⊢[PRAAx] scaledWordWindow p k F R S X d U (j*M)
      (powerPrefix A M K j) (jetPower (pw p k) F R S (wordLength d U) B j)) :
    Γ ⊢[PRAAx] scaledWordWindow p k F R S X d U (succ j*M)
      (powerPrefix A M K (succ j)) (jetPower (pw p k) F R S (wordLength d U) B (succ j)) := by
  ipra_rw [prefix_succ _ _ _ _ hj,jet_power_succ,succ_mul] using [subst_scaledWordWindow,subst_product]
  unfold scaledWordWindow
  ipra_enter [hi] with [hp,hq,hF,hR,ha,hn,ih] using
    [subst_prime,subst_scaledWordAt,subst_scaledWordWindow,subst_scaledWords,subst_padded,subst_product,
      subst_entry,subst_powerPrefix,subst_jetMul,subst_jetPower,subst_wordLength]
  ipra_scope i sh Δ shifting [M,j]
  have hr := Common.le_of_lt_succ (le_trans hi hn)
  have inside := Common.lt_succ_of_le (le_trans hr (le_add_left M' (j'*M')))
  refine scaled_slot_congr (padded_inside _ _ _ inside) (.eqRefl _) ?_
  exact scaled_word_window_product _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR ih ha hi hr

theorem scaled_word_power_window (p k F R S X d U M A B K j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (ha : Γ ⊢[PRAAx] scaledWords p k F R S X d U A B)
    (hn : Γ ⊢[PRAAx] le (wordLength d U) (succ M)) (hj : Γ ⊢[PRAAx] le j K) :
    Γ ⊢[PRAAx] scaledWordWindow p k F R S X d U (j*M)
      (powerPrefix A M K j) (jetPower (pw p k) F R S (wordLength d U) B j) := by
  ipra_binduct_upto j using [subst_scaledWordWindow,subst_powerPrefix,subst_jetPower,subst_wordLength]
  · ipra_rw [zero_mul,prefix_zero,jet_power_zero] using [subst_scaledWordWindow]
    unfold scaledWordWindow
    ipra_enter [hi] with [hp,hq,hF,hR] using
      [subst_prime,subst_scaledWordAt,subst_padded,subst_entry,subst_jetUnit,subst_wordLength]
    exact scaled_word_singleton_at _ _ _ _ _ _ _ _ _ hp hq hF hR hi
  · ipra_step [ih,hi] with [hp,hq,hF,hR,ha,hn,hj] using
      [subst_prime,subst_scaledWordWindow,subst_scaledWords,subst_powerPrefix,subst_jetPower,subst_wordLength]
    exact scaled_word_power_step _ _ _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR ha hn (le_trans hi hj) ih

theorem scaled_words_power (p k F R S X d U M A B K : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (ha : Γ ⊢[PRAAx] scaledWords p k F R S X d U A B)
    (hn : Γ ⊢[PRAAx] le (wordLength d U) (succ M)) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] scaledWords p k F R S X d U (power A M K) (jetPower (pw p k) F R S (wordLength d U) B K) := by
  have bound := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right M hk)
  exact scaled_word_window_prefix (scaled_word_power_window _ _ _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR ha hn (le_refl K))
    (le_trans hn (Common.succ_le_succ bound))

#print axioms scaled_word_singleton_at
#print axioms scaled_word_power_window
#print axioms scaled_words_power

end LeanProofs.IPRA.Algebra.FiniteSeries
