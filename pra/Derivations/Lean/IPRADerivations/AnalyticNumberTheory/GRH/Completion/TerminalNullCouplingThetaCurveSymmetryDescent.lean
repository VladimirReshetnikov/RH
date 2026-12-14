import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveSymmetry
import IPRADerivations.Algebra.FiniteSeries.OrbitDescent
import IPRADerivations.Algebra.FiniteSeries.TwistDescent

/-! # A symmetry in an extension supplies the original coordinate change

Use the split coefficient map from the integral twist test. For
substitution, also require linearity of the retraction over the
base algebra. Only the generator action is taken in the extension. -/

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
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open ModularArithmetic (primePowerInverse prime_power_inverse)
open TerminalJetExponential (inertDegree inert_square)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem curve_symmetry_descent (φ ψ : PTm 2) (p k D I R S J r s x y d a P b f Z g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hd : Γ ⊢[PRAAx] le one d)
    (split : Γ ⊢[PRAAx] splitCoeffMap φ ψ (pw p k) D R S J r s x y)
    (lin : Γ ⊢[PRAAx] coeffLinear φ ψ (pw p k) D R S J r s x y)
    (seed : Γ ⊢[PRAAx] orbitSeed p k J r s Z I)
    (sym : let q := pw p k
      let Y := jetMap φ (succ d) x (translatedCoordinate p k D R S d a)
      Γ ⊢[PRAAx] jetRescale q J r s (succ d) Z Y ≐ evalJet q J r s d (succ d) Y g)
    (act : Γ ⊢[PRAAx] scalarCurveAction p k D I R S d a P b f) :
    let E := descendedOrbit ψ (pw p k) D J r s y d Z g I (primePowerInverse p k I)
    Γ ⊢[PRAAx] scalarCurveData p k D I R S d a P b E f := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have init := translated_coordinate_initial p k D R S d a hp hq hD hR hd
  have div := translated_coordinate_divisible p k D R S d a hp hq hD hR
  have fix := translated_coordinate_fixed p k D R S d a hq hD hR
  unfold splitCoeffMap at split
  ipra_rcases split as ⟨hJ,hr,hom,ret,_⟩
  have change := orbit_descent φ ψ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hJ hr hD hR hom ret lin
    hd seed.andE₁ seed.andE₂.andE₁ seed.andE₂.andE₂ init.andE₁ init.andE₂ div fix sym
  exact .andI change.andE₁ (.andI change.andE₂ act)

#print axioms curve_symmetry_descent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
