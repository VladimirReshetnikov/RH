import IPRADerivations.Algebra.FiniteSeries.RationalRootWordPower
import IPRADerivations.Algebra.FiniteSeries.RescaleForms
import IPRADerivations.Analysis.Polynomials.Products.RationalTupleProduct

/-! # Compare indexed products of rational and modular tables

A separate comparison for each factor suffices. Only the first
wordLength positions are read at each stage, even for a long product. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Analysis
open RationalTupleProduct
open LeanProofs.IPRA.Analysis.RationalPolynomialProductGaussianEmbedding (subst_product)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_words_unit (p k F R S X d U : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    Γ ⊢[PRAAx] scaledWords p k F R S X d U (unit (wordLength d U))
      (jetUnit (pw p k) F R S (wordLength d U)) := by
  unfold scaledWords
  ipra_enter [hi] with [hp,hq,hF,hR] using
    [subst_prime,subst_scaledWordAt,subst_entry,subst_jetUnit,subst_unit,subst_wordLength]
  exact scaled_slot_congr (unit_at _ _ (le_of_lt hi)) (.eqRefl _)
    (scaled_word_singleton_at _ _ _ _ _ _ _ _ _ hp hq hF hR hi)

theorem scaled_words_fold (f g : PTm 2) (p k F R S X d U L x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      scaledWords (Syn.shift p) (Syn.shift k) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (Syn.shift X) (Syn.shift d) (Syn.shift U) (inst2 f (var 0) (Syn.shift x))
        (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] scaledWords p k F R S X d U (fold f (wordLength d U) L x)
      (jetProduct g (pw p k) F R S (wordLength d U) L y) := by
  ipra_binduct_upto L using [subst_scaledWords,subst_fold,subst_jetProduct,subst_wordLength]
  · ipra_rw [RationalTupleProduct.fold_zero,jet_product_zero] using [subst_scaledWords]
    exact scaled_words_unit _ _ _ _ _ _ _ _ hp hq hF hR
  · ipra_step [ih,hi] with [hp,hq,hF,hR] using
      [subst_prime,subst_scaledWords,subst_fold,subst_jetProduct,subst_wordLength]
    ipra_rw [RationalTupleProduct.fold_succ,jet_product_succ] using [subst_scaledWords]
    exact scaled_words_product _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR
      ih (rows.allOpen.wk2.impE hi) (by ipra_le!) (by ipra_le!)

/-- To compare a product of substitutions, compare each evaluation separately.
The rational family f need not encode the modular parameters. -/
theorem scaled_form_product (f g : PTm 2) (p k F R S X d U L x y A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      scaledWords (Syn.shift p) (Syn.shift k) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (Syn.shift X) (Syn.shift d) (Syn.shift U) (inst2 f (var 0) (Syn.shift x))
        (evalJet (pw (Syn.shift p) (Syn.shift k)) (Syn.shift F) (Syn.shift R) (Syn.shift S)
          (Syn.shift d) (wordLength (Syn.shift d) (Syn.shift U))
          (inst2 g (var 0) (Syn.shift y)) (Syn.shift A)))) :
    Γ ⊢[PRAAx] scaledWords p k F R S X d U (fold f (wordLength d U) L x)
      (formProduct g (pw p k) F R S d U L y A) := by
  refine scaled_words_fold _ _ _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR ?_
  ipra_enter [hi] using [subst_tripleData,subst_scaledWords,subst_inst2,pw]
  ipra_rw [eval_form_body] using [subst_scaledWords]
  exact rows.allOpen.wk.impE hi

#print axioms scaled_form_product
#print axioms scaled_words_unit
#print axioms scaled_words_fold

end LeanProofs.IPRA.Algebra.FiniteSeries
