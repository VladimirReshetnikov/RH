import IPRADerivations.Algebra.NegativeSevenResidue
import IPRADerivations.Algebra.DividedPowers.SepticLocalTangent
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaLocalModel

/-! # The degree-seven inert tests at primes congruent to 3 modulo 4

For p > 3 and −7 nonsquare, construct the coordinate in a simple
local ring. The same multiplier works at every positive precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra
open DividedPowers.RationalMap
open LeanProofs.IPRA.PTm (num)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inert_seven_family {p₀ : ℕ} (hp : p₀.Prime) (large : 3 < p₀) (mod4 : p₀ % 4 = 3)
    (ns : ¬ IsSquare (-7 : ZMod p₀)) :
    let p := (num p₀ : PTm n)
    ∃ b : PTm n, (Γ ⊢[PRAAx] neg (rem b p ≐ zero)) ∧
    ∀ d S s : PTm n, (Γ ⊢[PRAAx] le one d) → inertModelTests 3 Γ p b d S s := by
  obtain ⟨L, ringL, domainL, charL, localL, π, v, k, ⟨model⟩, smooth, tangent⟩ :=
    septic_local_tangent hp large mod4 ns
  rw [show (-7 : L) = -((2*3+1 : ℕ) : L) by norm_num] at tangent
  have miss : ¬ IsSquare (-((2*3+1 : ℕ) : ZMod p₀)) := by norm_num; exact ns
  obtain ⟨b, hb, tests⟩ := nonsplit_local_model (Γ := Γ) model tangent hp smooth (.inr miss)
  exact ⟨b, hb, fun d S s hd => (tests d S hd).2 miss s⟩

theorem inert_seven_classes {p₀ : ℕ} (hp : p₀.Prime) (large : 3 < p₀)
    (residue : p₀ % 28 = 3 ∨ p₀ % 28 = 19 ∨ p₀ % 28 = 27) :
    let p := (num p₀ : PTm n)
    ∃ b : PTm n, (Γ ⊢[PRAAx] neg (rem b p ≐ zero)) ∧
    ∀ d S s : PTm n, (Γ ⊢[PRAAx] le one d) → inertModelTests 3 Γ p b d S s := by
  haveI : Fact p₀.Prime := ⟨hp⟩
  obtain ⟨mod4, ns⟩ := nonsquare_neg_seven.mpr residue
  exact inert_seven_family hp large mod4 ns

#print axioms inert_seven_family
#print axioms inert_seven_classes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
