import IPRADerivations.Algebra.FiniteSeries.ExponentialLayers
import IPRADerivations.Algebra.FiniteSeries.BalancedProduct

/-! # Multiply a cleared exponential by a word table -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def clearedProduct (p k F R S X d L W A m : PTm n) :=
  let q := pw p k
  let N := wordLength d L
  jetMul q F R S N (wordDilation q F d L p (wordTable d L q F W))
    (clearedExp p k F R S X d L A m)
omit [Coefficients] in
ipra_subst clearedProduct [subst_jetMul,subst_wordDilation,subst_wordTable,subst_clearedExp,subst_wordLength,pw]

variable [ModularCoefficients]

theorem cleared_product_balance (p k F R S X d L W A m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (wordBlock d L * two)) :
    let q := pw p k
    let N := wordLength d L
    Γ ⊢[PRAAx] jetMul q F R S N (wordTable d L q F W) (jetExponential p k F R S X d N A m) ≐
      wordBalance q F d L p (clearedProduct p k F R S X d L W A m) := by
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  exact balanced_word_product _ _ _ _ _ _ _ _ _ _ hq hF
    (cleared_exp_support _ _ _ _ _ _ _ _ _ _ supp) (cleared_exp_balance _ _ _ _ _ _ _ _ _ _ hp hA)

theorem cleared_product_top (p k F R S X d L W A m e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (wordBlock d L * two))
    (w : Γ ⊢[PRAAx] word d L e d) :
    let q := pw p k
    let N := wordLength d L
    let i := wordIndex d L e d
    Γ ⊢[PRAAx] entry (jetMul q F R S N (wordTable d L q F W) (jetExponential p k F R S X d N A m)) i ≐
      entry (clearedProduct p k F R S X d L W A m) i := by
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  exact balanced_word_product_top _ _ _ _ _ _ _ _ _ _ _ hq hF
    (cleared_exp_support _ _ _ _ _ _ _ _ _ _ supp) (cleared_exp_balance _ _ _ _ _ _ _ _ _ _ hp hA) w

#print axioms cleared_product_balance
#print axioms cleared_product_top

end LeanProofs.IPRA.Algebra.FiniteSeries
