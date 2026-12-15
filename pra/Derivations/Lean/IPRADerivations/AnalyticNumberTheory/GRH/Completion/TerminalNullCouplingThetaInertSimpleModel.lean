import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertBoundedModel
import IPRADerivations.Algebra.DividedPowers.TableSimpleLift

/-! # Inert tests for a simple residue presentation

Choose the multiplier once at the fixed prime and realize the
coordinate at every positive precision term. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra
open DividedPowers.RationalMap DividedPowers.TableRing
open LeanProofs.IPRA.PTm (num)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inert_simple_model {L : Type*} [CommRing L] [IsDomain L]
    [IsIntegrallyClosed L] [CharZero L]
    {p₀ r₀ : ℕ} {v : L} {V₀ P₀ : Polynomial L}
    (ρ : L →+* ZMod p₀) (kernel : ∀ x, ρ x = 0 → (p₀ : L) ∣ x)
    (presentation : SimpleResiduePresentation ρ)
    (symmetry : TangentCoordinate v (-((2*r₀+1 : ℕ) : L)) V₀ P₀ r₀)
    (prime₀ : p₀.Prime) (twoUnit : IsUnit (2 : L))
    (good : IsUnit (v^4 - 64)) (nonsquare : ¬ IsSquare (-((2*r₀+1 : ℕ) : ZMod p₀))) :
    let p := (num p₀ : PTm n)
    ∃ b : PTm n, (Γ ⊢[PRAAx] neg (rem b p ≐ zero)) ∧
    ∀ d S s : PTm n, (Γ ⊢[PRAAx] le one d) → inertModelTests r₀ Γ p b d S s := by
  intro p
  haveI : Fact p₀.Prime := ⟨prime₀⟩
  obtain ⟨b, hb, tests⟩ := inert_model_of_lifts (Γ := Γ) ρ kernel symmetry prime₀
    twoUnit good nonsquare
  refine ⟨b, hb, ?_⟩
  intro d S s hd
  apply tests d S s hd
  intro c hq hn
  exact table_simple_parameter c prime₀ hq (le_trans hd (le_add_right d d)) hn presentation v

#print axioms inert_simple_model

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
