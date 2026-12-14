import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaReducedRamified
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaEquationUnique

/-! # A single reduced exponent polynomial in each branch

Every solution of the reduced equations gives the evaluation
of this same polynomial on the chosen row. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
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

def CurveBranch.step (s : CurveBranch) : PTm n :=
  match s with
  | .inert => two
  | .ramified => one

def CurveBranch.reducedSeries (s : CurveBranch) (p F R S d C X : PTm n) :=
  match s with
  | .inert => inertSeries p F R S d C X
  | .ramified => ramifiedExponentSeries p F R S d C X

theorem equations_computed (s : CurveBranch) (p F R S d L M i C X : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (guard : Γ ⊢[PRAAx] s.guard p) :
    let B := networkForm p F R S d L M i
    let ev := evalJet p F R S d (wordLength d L) B
    Γ ⊢[PRAAx] s.equations p F R S d L M i C X
      (ev (linearFrobeniusSeries p F R S d X s.step)) (ev (s.reducedSeries p F R S d C X)) := by
  cases s with
  | inert => exact inert_form_computed p F R S d L M i C X hp hF hR
  | ramified => exact ramified_form_computed p F R S d L M i C X hp hF hR guard

theorem equations_reduced_series (s : CurveBranch) (p F R S d L M i C X Y E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (guard : Γ ⊢[PRAAx] s.guard p) (hd : Γ ⊢[PRAAx] le one d)
    (data : Γ ⊢[PRAAx] s.equations p F R S d L M i C X Y E) :
    let B := networkForm p F R S d L M i
    Γ ⊢[PRAAx] E ≐ evalJet p F R S d (wordLength d L) B (s.reducedSeries p F R S d C X) :=
  equations_unique s _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hF hR guard hd data
    (equations_computed s p F R S d L M i C X hp hF hR guard)

#print axioms equations_computed
#print axioms equations_reduced_series

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
