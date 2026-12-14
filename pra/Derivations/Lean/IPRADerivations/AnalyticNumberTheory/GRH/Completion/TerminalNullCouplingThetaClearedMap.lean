import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedWeighted
import IPRADerivations.Foundations.FamilyComposition

/-! Compute each cleared exponential directly from its argument.
The family parameter contains the shared arithmetic data only once. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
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

def expData (p k F R S X d L : PTm n) :=
  pairT (FiniteSeries.productData p k F R S X) (pairT d L)
ipra_subst expData [FiniteSeries.subst_productData]

def expProgram : PTm 2 :=
  let t := fstT (var 1)
  let a := fstT (fstT t)
  let b := sndT (fstT t)
  let c := sndT t
  let d := fstT (sndT (var 1))
  clearedExp (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c)
    d (sndT (sndT (var 1))) (var 0) (quo d two)

theorem exp_program_at (p k F R S X d L A : PTm n) :
    Γ ⊢[PRAAx] inst2 expProgram A (expData p k F R S X d L) ≐
      clearedExp p k F R S X d L A (quo d two) := by
  ipra_eval [expProgram,expData,FiniteSeries.productData,subst_clearedExp,quo]

theorem exp_matches_map (f : PTm 2) (p k F R S X d L H x : PTm n) :
    Γ ⊢[PRAAx] expMatches f (mapFamily expProgram f) p k F R S X d L H x
      (pairT (expData p k F R S X d L) x) := by
  unfold expMatches
  ipra_enter [_hi] using [subst_expData]
  exact ((map_family_at _ _ _ _ _).eqTrans (exp_program_at _ _ _ _ _ _ _ _ _)).eqSymm

#print axioms exp_program_at
#print axioms exp_matches_map

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
