import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedMap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedProduct
import IPRADerivations.Algebra.FiniteSeries.WeightedFactors
import IPRADerivations.Algebra.FiniteSeries.WeightedWords

/-! Assemble the entire family from the individual cleared factors.

The argument family f and the integral prefactor family g share an
index. Each factor in h is read once, with the same weight used in
the sum of arguments and the product of prefactors. -/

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

def factorMatches (h f g : PTm 2) (p k F R S X d L H z x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift H) ⟶
    inst2 h (var 0) (Syn.shift z) ≐
      clearedProduct (Syn.shift p) (Syn.shift k) (Syn.shift F) (Syn.shift R)
        (Syn.shift S) (Syn.shift X) (Syn.shift d) (Syn.shift L)
        (inst2 g (var 0) (Syn.shift y)) (inst2 f (var 0) (Syn.shift x)) (quo (Syn.shift d) two))
ipra_subst factorMatches [subst_clearedProduct,subst_inst2,quo,Syn.subst_shift,Syn.shift_subst]

theorem cleared_weighted_factors (h f g : PTm 2) (p k F R S X d L H W z x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (rows : Γ ⊢[PRAAx] wordOrders f (pw p k) F d L (FiniteSeries.wordBlock d L * two) H x)
    (factors : Γ ⊢[PRAAx] factorMatches h f g p k F R S X d L H z x y) :
    let q := pw p k
    let N := wordLength d L
    Γ ⊢[PRAAx] weightedProduct h q F R S N H W z ≐
      clearedProduct p k F R S X d L (weightedWords g d L q F R S H W y)
        (weightedSum f q F N H W x) (quo d two) := by
  intro q N
  have pref := word_dilation_weighted_words g d L q F R S p H W y hq hF hR
  have exps := cleared_exp_weighted f _ p k F R S X d L H W x _ hp hq hF hR rows
    (exp_matches_map _ _ _ _ _ _ _ _ _ _ _)
  refine Prf.eqTrans ?_ (jet_mul_congr q F R S N pref exps).eqSymm
  refine weighted_product_mul _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR ?_
  unfold N q
  ipra_enter [hi] using [subst_wordLength,subst_dilateData,subst_expData,pw]
  refine (factors.allOpen.wk.impE hi).eqTrans ?_
  exact (jet_mul_congr _ _ _ _ _ (dilate_map_at _ _ _ _ _ _ _ _)
    ((map_family_at _ _ _ _ _).eqTrans (exp_program_at _ _ _ _ _ _ _ _ _))).eqSymm

#print axioms cleared_weighted_factors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
