import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedBoundedModel
import IPRADerivations.Algebra.DividedPowers.TableQuadraticLift

/-! # Ramified tests for a simple residue presentation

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

theorem ramified_simple_model {L : Type*} [CommRing L] [IsDomain L] [IsIntegrallyClosed L] [CharZero L]
    {p₀ r : ℕ} {v y : L} {V₀ P₀ : Polynomial L}
    {M : Type*} [CommRing M] [IsDomain M] [CharZero M] [IsIntegrallyClosed M]
    {π₀ : M →+* ZMod p₀} {ι : M →+* L}
    (presentation : SimpleResiduePresentation π₀) (ext : RamifiedQuadraticBasis π₀ ι y)
    (first : OddCoordinate v y V₀ P₀ r) (prime₀ : p₀.Prime) (degree : 2*r+1 = p₀)
    (twoUnit : IsUnit (2 : L)) (good : IsUnit (v^4 - 64)) :
    let p := (num p₀ : PTm n)
    ∃ b : PTm n, (Γ ⊢[PRAAx] neg (rem b p ≐ zero)) ∧
    ∀ d S : PTm n, (Γ ⊢[PRAAx] le one d) → ramifiedModelTests Γ p b d S := by
  intro p
  haveI : Fact p₀.Prime := ⟨prime₀⟩
  obtain ⟨π, _, ramified, kernel⟩ := ext.residue prime₀
  have nz : y ≠ 0 := by
    intro eq
    have src := ext.square
    rw [eq, zero_pow (by decide), _root_.eq_neg_iff_add_eq_zero, _root_.zero_add] at src
    exact Nat.cast_ne_zero.mpr prime₀.ne_zero src
  obtain ⟨b, hb, tests⟩ := ramified_model_of_lifts (Γ := Γ) π kernel first prime₀ degree
    twoUnit nz ramified (by simpa only [map_sub, map_pow, map_ofNat] using good.map π)
  refine ⟨b, hb, ?_⟩
  intro d S hd
  apply tests d S hd
  intro c hq hn z sq
  exact table_quadratic_lift c prime₀ hq (le_trans hd (le_add_right d d)) hn presentation ext v z sq

#print axioms ramified_simple_model

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
