import IPRADerivations.Algebra.FiniteSeries.WordTopProduct
import IPRADerivations.Algebra.FiniteSeries.WordTable

/-! # Recover the top degree after transferring a scalar to a word table -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem balanced_word_product (q F R S d L p W A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) B)
    (eq : Γ ⊢[PRAAx] A ≐ wordBalance q F d L p B) :
    let N := wordLength d L
    let T := wordTable d L q F W
    Γ ⊢[PRAAx] jetMul q F R S N T A ≐
      wordBalance q F d L p (jetMul q F R S N (wordDilation q F d L p T) B) :=
  (jet_mul_congr _ _ _ _ _ (.eqRefl _) eq).eqTrans
    (word_balance_mul _ _ _ _ _ _ _ _ _ hq hF (word_table_support _ _ _ _ _) supp).eqSymm

theorem balanced_word_product_top (q F R S d L p W A B e : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) B)
    (eq : Γ ⊢[PRAAx] A ≐ wordBalance q F d L p B) (w : Γ ⊢[PRAAx] word d L e d) :
    let N := wordLength d L
    let T := wordTable d L q F W
    let i := wordIndex d L e d
    Γ ⊢[PRAAx] entry (jetMul q F R S N T A) i ≐
      entry (jetMul q F R S N (wordDilation q F d L p T) B) i :=
  (entry_congr (balanced_word_product _ _ _ _ _ _ _ _ _ _ hq hF supp eq) (.eqRefl _)).eqTrans
    (word_balance_top _ _ _ _ _ _ _ _ _ _ hq w)

#print axioms balanced_word_product
#print axioms balanced_word_product_top

end LeanProofs.IPRA.Algebra.FiniteSeries
