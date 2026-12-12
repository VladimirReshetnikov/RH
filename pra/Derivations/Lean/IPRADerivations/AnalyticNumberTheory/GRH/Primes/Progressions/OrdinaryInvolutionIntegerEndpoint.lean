import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionScheduled

/-! Reduce ordinary RH to two integer ranges. Each range uses a
single fixed grid throughout. Only the starting dyadic exponent
is left to choose, so it can pay for the arithmetic cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 5600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open RHContourCorrectionPrefix (cap)
open RHEndpointUnit (cutoff unitContext)

namespace Path

variable {Γ : List (Fm PTm 1)} (N y j : PTm 1)

def chosen :=
  let a := basis N y zero
  let b := a.base
  let C := cap j a.U a.V
  scheduled N y (width b) (refinement b C) (depth b C) (gap b C) j zero (right b) (slope b C)

theorem of_integers (hN : Γ ⊢[PRAAx] le (num 100) N) :
    let s := chosen N y j
    (Γ ⊢[PRAAx] s.integers N y j) →
    (Γ ⊢[PRAAx] le one s.W ⋏ le one s.D ⋏ s.test N y (s.germ N y j)) := by
  intro s bounds
  let a := basis N y zero
  let b := a.base
  let C := cap j a.U a.V
  have guards := paid (Γ := Γ) b C
  have geometry := room b C hN
  exact .andI (le_trans Common.one_le_two guards.andE₁) (.andI geometry.andE₁
    (test N y (width b) (refinement b C) (depth b C) (gap b C) j zero (right b) (slope b C)
      hN guards geometry bounds))

end Path

def integerRange (y j : PTm 1) := (Path.chosen cutoff y j).integers cutoff y j

def inputsOfRange (y j : PTm 1) (bound : unitContext ⊢[PRAAx] integerRange y j) : Inputs y := by
  let s := Path.chosen cutoff y j
  have h := Path.of_integers cutoff y j (le_add_left _ _) bound
  exact ⟨s,s.germ cutoff y j,h.andE₁,h.andE₂.andE₁,h.andE₂.andE₂⟩

theorem rh_of_integer_ranges (j k : PTm 1)
    (first : unitContext ⊢[PRAAx] integerRange cutoff j)
    (second : unitContext ⊢[PRAAx] integerRange (two*cutoff) k) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_terminal_observations (inputsOfRange cutoff j first) (inputsOfRange (two*cutoff) k second)

#print axioms Path.of_integers
#print axioms rh_of_integer_ranges

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
