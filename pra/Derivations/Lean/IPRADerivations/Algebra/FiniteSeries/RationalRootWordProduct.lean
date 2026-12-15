import IPRADerivations.Algebra.FiniteSeries.RationalRootWords
import IPRADerivations.Algebra.FiniteSeries.RationalRootUnit
import IPRADerivations.Analysis.Polynomials.Products.RationalConvolutionWindow

/-! # Products of zero-extended packed series

Use a zero-extended rational input on the left. This includes a singleton
constant multiplied by a polynomial of arbitrary length. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Analysis.GaussianRationalPolynomialProduct (data subst_data)
open LeanProofs.IPRA.Analysis.RationalPolynomialProductGaussianEmbedding (product subst_product product_lookup)
open LeanProofs.IPRA.Analysis.RationalPolynomialBuffersGaussianEmbedding (padded subst_padded padded_inside)
open LeanProofs.IPRA.Analysis.RationalEulerProduct (coefficient_window window_cell)
open LeanProofs.IPRA.Analysis.RationalSumPadding (paddedBody)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def scaledWordWindow (p k F R S X d U L A C : PTm n) :=
  Fm.all (lt (var 0) (wordLength (Syn.shift d) (Syn.shift U)) ⟶
    scaledWordAt (Syn.shift p) (Syn.shift k) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift X)
      (Syn.shift d) (Syn.shift U) (var 0) (padded (Syn.shift A) (Syn.shift (succ L)) (var 0))
      (entry (Syn.shift C) (var 0)))
omit [Coefficients] in
ipra_subst scaledWordWindow
  [Syn.subst_shift,Syn.shift_subst,subst_scaledWordAt,subst_padded,subst_entry,subst_wordLength]

theorem scaled_word_window_at {p k F R S X d U L A C i : PTm n}
    (h : Γ ⊢[PRAAx] scaledWordWindow p k F R S X d U L A C) (hi : Γ ⊢[PRAAx] lt i (wordLength d U)) :
    Γ ⊢[PRAAx] scaledWordAt p k F R S X d U i (padded A (succ L) i) (entry C i) := by
  ipra_elim h at i with [hi] using [scaledWordWindow,subst_scaledWordAt,subst_padded,subst_entry,subst_wordLength]

theorem scaled_word_window_prefix {p k F R S X d U L A C : PTm n}
    (h : Γ ⊢[PRAAx] scaledWordWindow p k F R S X d U L A C) (hl : Γ ⊢[PRAAx] le (wordLength d U) (succ L)) :
    Γ ⊢[PRAAx] scaledWords p k F R S X d U A C := by
  unfold scaledWords
  ipra_enter [hi] with [h,hl] using [subst_scaledWordWindow,subst_scaledWordAt,subst_entry]
  exact scaled_slot_congr (padded_inside _ _ _ (le_trans hi hl)).eqSymm (.eqRefl _)
    (scaled_word_window_at h hi)

theorem scaled_word_window_of_prefix {p k F R S X d U L A C : PTm n}
    (h : Γ ⊢[PRAAx] scaledWords p k F R S X d U A C) (hl : Γ ⊢[PRAAx] le (wordLength d U) (succ L)) :
    Γ ⊢[PRAAx] scaledWordWindow p k F R S X d U L A C := by
  unfold scaledWordWindow
  ipra_enter [hi] with [h,hl] using [subst_scaledWords,subst_scaledWordAt,subst_entry,subst_padded]
  exact scaled_slot_congr (padded_inside _ _ _ (le_trans hi hl)) (.eqRefl _) (scaled_words_at h hi)

variable [ModularCoefficients]

theorem scaled_word_window_product (p k F R S X A B C D d U L M m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (ha : Γ ⊢[PRAAx] scaledWordWindow p k F R S X d U L A C)
    (hb : Γ ⊢[PRAAx] scaledWords p k F R S X d U B D)
    (hm : Γ ⊢[PRAAx] lt m (wordLength d U)) (hr : Γ ⊢[PRAAx] le m M) :
    Γ ⊢[PRAAx] scaledWordAt p k F R S X d U m (entry (product A B L M) m)
      (entry (jetMul (pw p k) F R S (wordLength d U) C D) m) := by
  refine scaled_slot_congr ((product_lookup A B L M m (le_trans hr (le_add_left M L))).eqTrans
    (coefficient_window A B L M m)) (jet_mul_at (pw p k) F R S (wordLength d U) C D m hm) ?_
  refine scaled_slot_sum (paddedBody Analysis.RationalPolynomialProductGaussianEmbedding.contributionBody)
    (crossBody jetEntry jetEntry) p k F R S X (quo m (wordBlock d U))
    (inst2 wordMask m (pairT d U)) (succ m) (pairT (succ L) (data A B M m))
    (crossData (pw p k) F R S C D m) hp ?_
  ipra_enter [hi] with [hp,hq,hF,hR,ha,hb,hm,hr] using
    [subst_prime,subst_scaledWords,subst_scaledWordWindow,subst_scaledSlot,subst_wordLength,
      subst_wordBlock,quo,subst_inst2,subst_pairT,subst_data,subst_crossData]
  ipra_scope i sh Δ shifting [p,k,F,R,S,A,B,C,D,M,L,m]
  have left := Common.le_of_lt_succ hi
  refine scaled_slot_congr (window_cell A' B' L' M' m' i left hr)
    (convolution_pair_at (pw p' k') F' R' S' C' D' m' i) ?_
  exact scaled_word_pair hp hq hF hR hm hi (scaled_word_window_at ha (lt_of_le_of_lt left hm))
    (scaled_words_at hb (lt_of_le_of_lt (Common.monus_le_self m' i) hm))

theorem scaled_words_product (p k F R S X A B C D d U L M : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (ha : Γ ⊢[PRAAx] scaledWords p k F R S X d U A C)
    (hb : Γ ⊢[PRAAx] scaledWords p k F R S X d U B D)
    (hl : Γ ⊢[PRAAx] le (wordLength d U) (succ L)) (hr : Γ ⊢[PRAAx] le (wordLength d U) (succ M)) :
    Γ ⊢[PRAAx] scaledWords p k F R S X d U (product A B L M) (jetMul (pw p k) F R S (wordLength d U) C D) := by
  unfold scaledWords
  ipra_enter [hm] with [hp,hq,hF,hR,ha,hb,hl,hr] using
    [subst_prime,subst_scaledWords,subst_scaledWordAt,subst_wordLength,subst_product,subst_jetMul,subst_entry]
  exact scaled_word_window_product _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR
    (scaled_word_window_of_prefix ha hl) hb hm (Common.le_of_lt_succ (le_trans hm hr))

#print axioms scaled_word_window_of_prefix
#print axioms scaled_words_product
#print axioms scaled_word_window_at
#print axioms scaled_word_window_prefix
#print axioms scaled_word_window_product

end LeanProofs.IPRA.Algebra.FiniteSeries
