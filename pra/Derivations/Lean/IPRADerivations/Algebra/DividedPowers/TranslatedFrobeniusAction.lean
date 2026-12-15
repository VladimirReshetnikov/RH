import IPRADerivations.Algebra.DividedPowers.OrdinaryFrobeniusLeading
import IPRADerivations.Algebra.DividedPowers.OrdinaryModulus
import IPRADerivations.Algebra.DividedPowers.OddMapTests
import IPRADerivations.Algebra.DividedPowers.TranslatedRationalAction
import IPRADerivations.Algebra.FiniteSeries.ProjectCoordinates
import IPRADerivations.Algebra.FiniteSeries.ScalarUnits

/-! # A translated action and its leading residue from the same rows

Check the motion identities in the source table ring. Check the
Frobenius shape in the projected jet ring. Both tests use the same
three coded polynomials and give an action at variable precision. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open DividedPowers.TableRing DividedPowers.OrdinaryRing

open LeanProofs.IPRA.PTm (num)
open RationalMap

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The first nonzero row has index I+1. The projected algebra has
width J and relation U, independently of the index. -/
def projectedCurveAction (p k D I J R S U T d a P b f : PTm n) :=
  let q := pw p k
  let Y := translatedCoordinate p k D R S d a
  let reduced := projectJet p J (succ d) f
  jetRescale q D R S (succ d) P Y ≐ evalJet q D R S d (succ d) Y f ⋏
    (lt (succ I) (succ d) ⟶ jetVanish p J (succ d) reduced (succ I) ⋏
      entry reduced (succ I) ≐ coeffScale p J b (coeffUnit p J U T))

def scalarCurveAction (p k D I R S d a P b f : PTm n) :=
  projectedCurveAction p k D I I R S zero zero d a P b f

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]

theorem translated_frobenius_action {p₀ ν r ℓ : ℕ} (m : ℕ)
    (p k D I J R S U T d a z b A B C : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hd : Γ ⊢[PRAAx] le one d) (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (hJ : Γ ⊢[PRAAx] le one J) (hU : Γ ⊢[PRAAx] lt U (pw p J))
    (prime₀ : p₀.Prime)
    (modulus : Γ ⊢[PRAAx] num p₀ ≐ p) (index : Γ ⊢[PRAAx] num ν ≐ succ I)
    (degree : 2*r+1 = ν) (power : ν = p₀^ℓ)
    (hom : Γ ⊢[PRAAx] coeffHom projectBody (pw p k) D R S p J U T (pairT p J))
    (hA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero (pw p k) D)
    (hB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit (pw p k) D R S) :
    let q := pw p k
    let c : TableContext Γ := ⟨q,D,R,S,d,hq,hD,hR⟩
    let t : TableContext Γ := ⟨p,J,U,T,d,hp.andE₁,hJ,hU⟩
    let N := succ d
    let F := jetMapHom (atLength c N) t projectBody (pairT p J) hom
    let G := F.comp (initialJet c N hd)
    let e := F (constant (atLength c N) a)
    let u := constant (atLength t N) (coeffScale p J b (coeffUnit p J U T))
    ∀ (V P W : Polynomial (Carrier c)),
      OddIdentities (constantTable c a) (constantTable c z) V P W r →
      PolynomialRows c A (m+1) V → PolynomialRows c B (m+1) (P^2) →
      PolynomialRows c C (m+1) (P*W) →
      V.map G = Polynomial.C (u^2) * Polynomial.X^ν → P.map G = 1 →
      W.map G = Polynomial.C u * H (Polynomial.C e) Polynomial.X ^ r →
      (Γ ⊢[PRAAx] projectedCurveAction p k D I J R S U T d a z b
        (polynomialMapAction q D R S d a (num m) A B C)) := by
  intro q c t N F G e u V P W ids ra rb rc numV den vel
  refine .andI (translated_rational_action p k D R S d a z (num m) A B C hp hq hD hR hd odd
    hA hB (odd_identity_certificate ids ra rb rc)) ?_
  have rows := frobenius_leading c t projectBody (pairT p J) a A B C
    (coeffScale p J b (coeffUnit p J U T)) hom prime₀
    (jet_modulus_num (atLength t N) p₀ modulus) degree power
    (scalar_unit_fixed p J U T b hp.andE₁ hJ hU)
    hd (ModularArithmetic.odd_power p k odd) hB ra rb rc ⟨numV, den, vel⟩
  ipra_rw [index] at rows using [subst_jetVanish,subst_entry]
  exact .impI (.andI rows.andE₁.wk (rows.andE₂.wk.impE .hyp0))

#print axioms translated_frobenius_action

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
