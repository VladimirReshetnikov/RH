import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedBase
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedExpProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrobenius

/-! Move a natural multiplicity from the exponent argument to the factor.

The successor law for scalar action adds the normalized argument.
All powers of that argument already have the original values. -/

set_option autoImplicit false
set_option maxHeartbeats 2140000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cleared_exp_power (p k F R S X d L A t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (FiniteSeries.wordBlock d L * two)) :
    let q := pw p k
    let N := wordLength d L
    let exp := fun Z => clearedExp p k F R S X d L Z (quo d two)
    Γ ⊢[PRAAx] exp (jetScale q F N t A) ≐ jetPower q F R S N (exp A) t := by
  dsimp only
  ipra_induct t using [subst_clearedExp,subst_jetScale,subst_jetPower,subst_wordLength,pw,quo]
  · refine (cleared_exp_congr _ _ _ _ _ _ _ _ _ (jet_scale_zero _ _ _ _ (le_trans Common.one_le_two hq))).eqTrans ?_
    exact (cleared_exp_zero _ _ _ _ _ _ _ _ _ hp hq hF hR).eqTrans (jet_power_zero _ _ _ _ _ _).eqSymm
  · ipra_step [ih] with [hp,hq,hF,hR,supp,hA] using [subst_prime,subst_jetSupport,subst_jetVanish,
      FiniteSeries.subst_wordBlock,subst_wordLength,subst_clearedExp,subst_jetScale,subst_jetPower,pw,quo]
    refine (cleared_exp_congr _ _ _ _ _ _ _ _ _ (jet_scale_succ _ _ _ _ _ (le_trans Common.one_le_two hq))).eqTrans ?_
    refine Prf.eqTrans ?_ (jet_power_succ _ _ _ _ _ _ _).eqSymm
    refine Prf.eqTrans ?_ (jet_mul_congr _ _ _ _ _ ih (cleared_exp_scale_one _ _ _ _ _ _ _ _ _ _ hq hF hR))
    exact cleared_exp_product _ _ _ _ _ _ _ _ _ _ hp hq hF hR
      (jet_support_scale _ _ _ _ _ _ _ supp) (jet_support_scale _ _ _ _ _ _ _ supp)
      (jet_vanish_scale _ _ _ _ _ _ hA) (jet_vanish_scale _ _ _ _ _ _ hA)

#print axioms cleared_exp_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
