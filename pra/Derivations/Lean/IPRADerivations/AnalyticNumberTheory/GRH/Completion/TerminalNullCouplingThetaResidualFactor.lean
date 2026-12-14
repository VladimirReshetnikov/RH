import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightedFactors
import IPRADerivations.Algebra.FiniteSeries.WordProduct

/-! Include the residual integral series in the product of all forms.

The residual is scaled by its own degree once. Only the indexed
factors are raised to the multiplicities in W. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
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
open LeanProofs.IPRA.Foundations.FamilyComposition

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factorProduct (h : PTm 2) (q F R S p d L C H W z : PTm n) :=
  let N := wordLength d L
  jetMul q F R S N (wordDilation q F d L p (wordTable d L q F C))
    (weightedProduct h q F R S N H W z)
ipra_subst factorProduct [subst_jetMul,subst_wordLength,subst_wordDilation,subst_wordTable,subst_weightedProduct]

def totalPrefactor (g : PTm 2) (q F R S d L C H W y : PTm n) :=
  FiniteSeries.wordProduct d L q F R S C (weightedWords g d L q F R S H W y)
ipra_subst totalPrefactor [FiniteSeries.subst_wordProduct,subst_weightedWords]

theorem cleared_residual_factor (h f g : PTm 2) (p k F R S X d L C H W z x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (rows : Γ ⊢[PRAAx] wordOrders f (pw p k) F d L (FiniteSeries.wordBlock d L * two) H x)
    (factors : Γ ⊢[PRAAx] factorMatches h f g p k F R S X d L H z x y) :
    let q := pw p k
    let N := wordLength d L
    Γ ⊢[PRAAx] factorProduct h q F R S p d L C H W z ≐
      clearedProduct p k F R S X d L (totalPrefactor g q F R S d L C H W y)
        (weightedSum f q F N H W x) (quo d two) := by
  intro q N
  have eq := cleared_weighted_factors h f g p k F R S X d L H W z x y hp hq hF hR rows factors
  refine (jet_mul_congr q F R S N (.eqRefl _) eq).eqTrans ?_
  have pref := word_dilation_product d L q F R S p C (weightedWords g d L q F R S H W y)
    (le_trans Common.one_le_two hq) hF
  refine Prf.eqTrans ?_ (jet_mul_congr _ _ _ _ _ pref (.eqRefl _)).eqSymm
  exact (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqSymm

#print axioms cleared_residual_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
