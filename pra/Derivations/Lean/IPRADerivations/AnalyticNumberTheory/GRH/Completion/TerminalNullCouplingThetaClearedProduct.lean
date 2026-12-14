import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedExp
import IPRADerivations.Algebra.FiniteSeries.WordTopProduct
import IPRADerivations.Algebra.FiniteSeries.WordTable

/-! Multiply the integral prefactor and the cleared exponential.

The first factor contributes p to the power of its own degree. The
product recovers the uniformly cleared source after applying the
complementary weights, and agrees directly in the top block. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def clearedProduct (p k F R S X d L W A m : PTm n) :=
  let q := pw p k
  let N := wordLength d L
  jetMul q F R S N (wordDilation q F d L p (wordTable d L q F W))
    (clearedExp p k F R S X d L A m)
ipra_subst clearedProduct [subst_jetMul,subst_wordDilation,subst_wordTable,subst_clearedExp,subst_wordLength,pw]

theorem cleared_product_balance (p k F R S X d L W A m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (FiniteSeries.wordBlock d L * two)) :
    let q := pw p k
    let N := wordLength d L
    Γ ⊢[PRAAx] jetMul q F R S N (wordTable d L q F W) (jetExponential p k F R S X d N A m) ≐
      wordBalance q F d L p (clearedProduct p k F R S X d L W A m) := by
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  refine (jet_mul_congr _ _ _ _ _ (.eqRefl _) (cleared_exp_balance _ _ _ _ _ _ _ _ _ _ hp hA)).eqTrans ?_
  exact (word_balance_mul _ _ _ _ _ _ _ _ _ hq hF (word_table_support _ _ _ _ _)
    (cleared_exp_support _ _ _ _ _ _ _ _ _ _ supp)).eqSymm

theorem cleared_product_top (p k F R S X d L W A m e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (FiniteSeries.wordBlock d L * two))
    (w : Γ ⊢[PRAAx] word d L e d) :
    let q := pw p k
    let N := wordLength d L
    let i := FiniteSeries.wordIndex d L e d
    Γ ⊢[PRAAx] entry (jetMul q F R S N (wordTable d L q F W) (jetExponential p k F R S X d N A m)) i ≐
      entry (clearedProduct p k F R S X d L W A m) i := by
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  refine (entry_congr (cleared_product_balance _ _ _ _ _ _ _ _ _ _ _ hp hF supp hA) (.eqRefl _)).eqTrans ?_
  exact word_balance_top _ _ _ _ _ _ _ _ _ _ hq w

#print axioms cleared_product_balance
#print axioms cleared_product_top

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
