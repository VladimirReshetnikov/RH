import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTranslatedAddition
import IPRADerivations.Algebra.DividedPowers.IntegerAction

/-! # A polynomial in the translated parameter for every positive integer multiple

Induct on i for the argument (i+1) pz. The addition law is
needed at the variable speed of the induction hypothesis, so use it
after shifting the entire coefficient packet into that context. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open DividedPowers.OrdinaryRing DividedPowers.Euler

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem translated_multiples (p k D R S d a i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D)) (hd : Γ ⊢[PRAAx] le one d) :
    let q := pw p k
    let X := translatedX p k D R S d a
    let Y := translatedCoordinate p k D R S d a
    Γ ⊢[PRAAx] multipleAt q D R S d a X Y (coeffUnit q D R S)
      (cubicIteration q D R S d a d) (indeterminateJet q D R S (succ d)) i := by
  let c : TableContext Γ := ⟨pw p k, D, R, S, d, hq, hD, hR⟩
  refine integer_action c a (translatedX p k D R S d a) (translatedCoordinate p k D R S d a) i hd
    (translated_coordinate_initial p k D R S d a hp hq hD hR hd).andE₁
    (translated_x_polynomial p k D R S d a hp hq hD hR hd) ?_
  intro φ r s
  have hp' : φ :: Γ.map Fm.shift ⊢[PRAAx] prime (Syn.shift p) := by
    apply Prf.wk
    simpa only [Fm.shift, Syn.shift, subst_prime] using hp.shift
  let b := withIndex c φ
  have q' : φ :: Γ.map Fm.shift ⊢[PRAAx] le two (pw (Syn.shift p) (Syn.shift k)) := by
    simpa only [b, withIndex, c, Syn.shift, pw, subst_ap2] using b.hq
  have r' : φ :: Γ.map Fm.shift ⊢[PRAAx] lt (Syn.shift R) (pw (pw (Syn.shift p) (Syn.shift k)) (Syn.shift D)) := by
    simpa only [b, withIndex, c, Syn.shift, pw, subst_ap2] using b.hR
  have shift_context :
      withIndex c φ = (⟨pw (Syn.shift p) (Syn.shift k), Syn.shift D, Syn.shift R, Syn.shift S,
        Syn.shift d, q', b.hF, r'⟩ : TableContext (φ :: Γ.map Fm.shift)) := by
    simp only [withIndex, c, Syn.shift, pw, subst_ap2]
  rw [shift_context]
  simp only [Syn.shift, subst_translatedX, subst_translatedCoordinate]
  exact translated_addition (Syn.shift p) (Syn.shift k) (Syn.shift D) (Syn.shift R) (Syn.shift S)
    (Syn.shift d) (Syn.shift a) r s hp' q' b.hF r'

#print axioms translated_multiples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
